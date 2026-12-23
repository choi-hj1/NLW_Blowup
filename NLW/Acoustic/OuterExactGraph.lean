module

public import NLW.Acoustic.TiltedTimeActual
import all NLW.Acoustic.BaseFamilyOuterGraphBackground
import NLW.Scalar.SmoothRamp
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The graphs through the transition, with the correction for `r < 0`

Section 4.1, (4.8). In this file the graphs contain a further correction for `r < 0`. With `s = ε²
r` and with `H` for the function `B₁` they are

`B = 1 - s + ε² (Q^out + c₀) + ε³ H - ε⁴ χ(r) e`, `e = ∂_Ω⁻¹ (e₁ - ⟨e₁⟩)`,

where `χ = 1` for `r ≤ -1` and `χ = 0` for `r ≥ 0`. The last term does not occur in (4.8). It serves
to keep the nonconstant part of `𝒜(R) / ε²` of order `ε` on the whole logarithmic interval, where
`𝒜(R)` is the coefficient (4.1). This file treats the graphs only and does not prove that property.

The graph parameter is negative before `r = 0`. The profile `Q^out` extends a fixed short distance
above `κ = 1`, so the bounds are stated from some `sₗ` on, which may be negative. The bound `K` of
the correction enters the results on the graphs through `ε K ≤ 1`.

The results summarized here hold under the hypotheses of `exists_outerExactGraph_threshold`.
-/

public section

noncomputable section

open Set
open scoped ContDiff

namespace NLW

local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Angles" => ℝ × ℝ

/-- The cutoff `χ(s / ε²)` of the correction for `r < 0`, with which this file supplements the
graphs (4.8). -/
def outerExactGraphCutoff (ε s : ℝ) : ℝ := Real.smoothTransition (-(s / ε ^ 2))

/-- The graphs (4.8) with a further correction for `r < 0`; `e` is a function of the graph parameter
`s`, the angles and the direction. -/
def outerExactGraphHeight (ε c₀ : ℝ) (Q : Phys → ℝ) (H : Angles × Space → ℝ) (e : Phys → ℝ)
    (x : Phys) : ℝ :=
  baseFamilyOuterHeight ε c₀ Q H x - ε ^ 4 * (outerExactGraphCutoff ε x.1 * e x)

/-- Section 4.1: the bounds of the graph data on `[sₗ, sᵤ]`, where `sₗ` may be negative. The
derivative along the graph parameter is `ε ∂_s` for `Q` and `ε² ∂_s = ∂_r` for the correction, which
is needed only for `r ≤ 1`. -/
structure OuterExactGraphData (M K ε c₀ sₗ sᵤ : ℝ) (Q : Phys → ℝ) (H : Angles × Space → ℝ)
    (e : Phys → ℝ) : Prop where
  Q_smooth : ContDiff ℝ ∞ Q
  H_smooth : ContDiff ℝ ∞ H
  e_smooth : ContDiff ℝ ∞ e
  Q_periodic : AcousticPhysicalPeriodic Q
  H_periodic : AcousticPhysicalPeriodic (fun x : Phys ↦ H x.2)
  e_periodic : AcousticPhysicalPeriodic e
  size_nonneg : 0 ≤ K
  c₀_bound : |c₀| ≤ M
  Q_bound : ∀ s ∈ Icc sₗ sᵤ, ∀ (θ : Angles) (y : UnitSphere), |Q (s, θ, (y : Space))| ≤ M
  H_bound : ∀ (θ : Angles) (y : UnitSphere), |H (θ, (y : Space))| ≤ M
  Q_time : ∀ s ∈ Icc sₗ sᵤ, ∀ (θ : Angles) (y : UnitSphere),
    |ε * fderiv ℝ Q (s, θ, (y : Space)) (1, (0, 0), 0)| ≤ M
  e_bound : ∀ s ∈ Icc sₗ sᵤ, s ≤ ε ^ 2 → ∀ (θ : Angles) (y : UnitSphere),
    |e (s, θ, (y : Space))| ≤ K
  e_time : ∀ s ∈ Icc sₗ sᵤ, s ≤ ε ^ 2 → ∀ (θ : Angles) (y : UnitSphere),
    |ε ^ 2 * fderiv ℝ e (s, θ, (y : Space)) (1, (0, 0), 0)| ≤ K

theorem outerExactGraphCutoff_mem {ε s : ℝ} : outerExactGraphCutoff ε s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem contDiff_outerExactGraphCutoff (ε : ℝ) : ContDiff ℝ ∞ (outerExactGraphCutoff ε) :=
  Real.smoothTransition.contDiff.comp (contDiff_id.div_const _).neg

theorem outerExactGraphCutoff_eq_zero {ε s : ℝ} (hs : 0 ≤ s) : outerExactGraphCutoff ε s = 0 :=
  Real.smoothTransition.zero_of_nonpos (neg_nonpos.mpr (div_nonneg hs (sq_nonneg ε)))

/-- For `r ≤ -1` the correction is fully present. -/
theorem outerExactGraphCutoff_eq_one {ε s : ℝ} (hε : 0 < ε) (hs : s ≤ -ε ^ 2) :
    outerExactGraphCutoff ε s = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [← neg_div, le_div_iff₀ (pow_pos hε 2)]
  linarith only [hs]

/-- On the outgoing slab `s ≥ 0` the graphs are those of (4.8). -/
theorem outerExactGraphHeight_eq {ε c₀ : ℝ} {Q : Phys → ℝ} {H : Angles × Space → ℝ} {e : Phys → ℝ}
    {x : Phys} (hx : 0 ≤ x.1) :
    outerExactGraphHeight ε c₀ Q H e x = baseFamilyOuterHeight ε c₀ Q H x := by
  rw [outerExactGraphHeight, outerExactGraphCutoff_eq_zero hx, zero_mul, mul_zero, sub_zero]

private theorem deriv_smoothTransition_of_neg {r : ℝ} (hr : r < 0) :
    deriv Real.smoothTransition r = 0 := by
  refine (Filter.EventuallyEq.deriv_eq (f := fun _ ↦ (0 : ℝ)) ?_).trans (deriv_const _ _)
  filter_upwards [Iio_mem_nhds hr] with z hz
  exact Real.smoothTransition.zero_of_nonpos (le_of_lt hz)

/-- Section 4.1, `d_B = 1 + O(ε)` at one point of the lifted section. The constant `D` bounds the
derivative of the cutoff; the correction enters only for `r ≤ 1`. -/
theorem abs_outerExactGraphHeight_time_le {M K ε c₀ D : ℝ} {Q : Phys → ℝ}
    {H : Angles × Space → ℝ} {e : Phys → ℝ} (hQs : ContDiff ℝ ∞ Q) (hHs : ContDiff ℝ ∞ H)
    (hes : ContDiff ℝ ∞ e) (hε : 0 < ε) (hK : 0 ≤ K)
    (hD : ∀ r : ℝ, |deriv Real.smoothTransition r| ≤ D) (x : Phys)
    (hQ : |ε * fderiv ℝ Q x (1, (0, 0), 0)| ≤ M) (he : x.1 ≤ ε ^ 2 → |e x| ≤ K)
    (het : x.1 ≤ ε ^ 2 → |ε ^ 2 * fderiv ℝ e x (1, (0, 0), 0)| ≤ K) :
    |fderiv ℝ (outerExactGraphHeight ε c₀ Q H e) x (1, (0, 0), 0) + 1| ≤
      ε * M + ε ^ 2 * ((D + 1) * K) := by
  let t := x.1
  let v : Phys := (1, (0, 0), 0)
  have hD₀ : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have hχ : HasDerivAt (outerExactGraphCutoff ε)
      (deriv Real.smoothTransition (-(t / ε ^ 2)) * -(1 / ε ^ 2)) t :=
    ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp t
      ((hasDerivAt_id t).div_const _).neg
  have h₁ := ((contDiff_baseFamilyOuterHeight ε c₀ hQs hHs).differentiable
    (by simp) x).hasFDerivAt
  have h₂ := (hχ.comp_hasFDerivAt x (hasFDerivAt_fst (p := x))).mul
    ((hes.differentiable (by simp) x).hasFDerivAt)
  have h₃ := (h₁.sub (h₂.const_mul (ε ^ 4))).fderiv
  have hval : fderiv ℝ (outerExactGraphHeight ε c₀ Q H e) x v =
      fderiv ℝ (baseFamilyOuterHeight ε c₀ Q H) x v - ε ^ 4 * (outerExactGraphCutoff ε t *
        fderiv ℝ e x v + e x * (deriv Real.smoothTransition (-(t / ε ^ 2)) * -(1 / ε ^ 2))) := by
    refine (congrArg (fun L : Phys →L[ℝ] ℝ ↦ L v) h₃).trans ?_
    simp only [sub_apply, smul_apply, add_apply, smul_eq_mul, Function.comp_apply]
    simp [t, v]
  have hbase : fderiv ℝ (baseFamilyOuterHeight ε c₀ Q H) x v = -1 + ε * (ε * fderiv ℝ Q x v) := by
    rw [fderiv_baseFamilyOuterHeight ε c₀ hQs hHs]
    have h0 : fderiv ℝ H x.2 v.2 = 0 := by
      change fderiv ℝ H x.2 0 = 0
      exact map_zero _
    rw [h0]
    simp only [v]
    ring
  have hev : fderiv ℝ (outerExactGraphHeight ε c₀ Q H e) x v + 1 = ε * (ε * fderiv ℝ Q x v) -
      ε ^ 2 * (outerExactGraphCutoff ε t * (ε ^ 2 * fderiv ℝ e x v) -
        deriv Real.smoothTransition (-(t / ε ^ 2)) * e x) := by
    rw [hval, hbase]
    field_simp
    ring
  rw [hev]
  have hq : |ε * (ε * fderiv ℝ Q x v)| ≤ ε * M := by
    rw [abs_mul, abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left hQ hε.le
  have hc : |outerExactGraphCutoff ε t * (ε ^ 2 * fderiv ℝ e x v)| ≤ K := by
    rcases le_or_gt t (ε ^ 2) with h₀ | h₀
    · rw [abs_mul, abs_of_nonneg outerExactGraphCutoff_mem.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) outerExactGraphCutoff_mem.2).trans
        (het h₀)
    · rw [outerExactGraphCutoff_eq_zero ((sq_nonneg ε).trans h₀.le), zero_mul, abs_zero]
      exact hK
  have hd : |deriv Real.smoothTransition (-(t / ε ^ 2)) * e x| ≤ D * K := by
    rcases le_or_gt t (ε ^ 2) with h₀ | h₀
    · rw [abs_mul]
      exact mul_le_mul (hD _) (he h₀) (abs_nonneg _) hD₀
    · rw [deriv_smoothTransition_of_neg (neg_neg_of_pos (div_pos ((pow_pos hε 2).trans h₀)
        (pow_pos hε 2))), zero_mul, abs_zero]
      exact mul_nonneg hD₀ hK
  refine (abs_sub _ _).trans (add_le_add hq ?_)
  rw [abs_mul, abs_of_pos (pow_pos hε 2)]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ((add_le_add hc hd).trans_eq ?_))
    (pow_pos hε 2).le
  ring

namespace OuterExactGraphData

variable {M K ε c₀ sₗ sᵤ : ℝ} {Q : Phys → ℝ} {H : Angles × Space → ℝ} {e : Phys → ℝ}

theorem contDiff_height (h : OuterExactGraphData M K ε c₀ sₗ sᵤ Q H e) :
    ContDiff ℝ ∞ (outerExactGraphHeight ε c₀ Q H e) :=
  (contDiff_baseFamilyOuterHeight ε c₀ h.Q_smooth h.H_smooth).sub
    (contDiff_const.mul (((contDiff_outerExactGraphCutoff ε).comp contDiff_fst).mul h.e_smooth))

theorem periodic_height (h : OuterExactGraphData M K ε c₀ sₗ sᵤ Q H e) :
    AcousticPhysicalPeriodic (outerExactGraphHeight ε c₀ Q H e) := by
  intro i x
  have h₁ : (x + acousticPhysicalAnglePeriod i).1 = x.1 := by simp [acousticPhysicalAnglePeriod]
  have h₂ := acousticPhysicalPeriodic_baseFamilyOuterHeight ε c₀ h.Q_periodic h.H_periodic i x
  simp only [outerExactGraphHeight, h₁, h₂, h.e_periodic i x]

/-- Section 4.1: every graph from `sₗ` on lies within `ε² m` of the constant height `1 - s + ε² c₀`,
with `m = sup |Q^out| + ε sup |H| + ε² K`. -/
theorem tiltedGraphBound (h : OuterExactGraphData M K ε c₀ sₗ sᵤ Q H e) (hε : 0 ≤ ε) {t : ℝ}
    (ht : t ∈ Icc sₗ sᵤ) :
    TiltedGraphBound (outerExactGraphHeight ε c₀ Q H e) ε c₀ (M + ε * M + ε ^ 2 * K) t := by
  intro θ y
  have h₁ := tiltedGraphBound_baseFamilyOuterHeight (c₀ := c₀) hε (h.Q_bound t ht) h.H_bound θ y
  have h₂ : |ε ^ 4 * (outerExactGraphCutoff ε t * e (t, θ, (y : Space)))| ≤ ε ^ 4 * K := by
    rcases le_or_gt 0 t with h₀ | h₀
    · rw [outerExactGraphCutoff_eq_zero h₀, zero_mul, mul_zero, abs_zero]
      exact mul_nonneg (by positivity) h.size_nonneg
    · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ε ^ 4), abs_mul,
        abs_of_nonneg outerExactGraphCutoff_mem.1]
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _)
        outerExactGraphCutoff_mem.2).trans (h.e_bound t ht (h₀.le.trans (sq_nonneg ε)) θ y))
        (by positivity)
  have he : outerExactGraphHeight ε c₀ Q H e (t, θ, (y : Space)) - (1 - t + ε ^ 2 * c₀) =
      (baseFamilyOuterHeight ε c₀ Q H (t, θ, (y : Space)) - (1 - t + ε ^ 2 * c₀)) -
        ε ^ 4 * (outerExactGraphCutoff ε t * e (t, θ, (y : Space))) := by
    unfold outerExactGraphHeight
    ring
  rw [he]
  refine (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  ring

/-- Section 4.1, `d_B = 1 + O(ε)`, on `[sₗ, sᵤ]`. -/
theorem abs_time_add_one_le (h : OuterExactGraphData M K ε c₀ sₗ sᵤ Q H e) (hε : 0 < ε) {D : ℝ}
    (hD : ∀ r : ℝ, |deriv Real.smoothTransition r| ≤ D) {t : ℝ} (ht : t ∈ Icc sₗ sᵤ)
    (θ : Angles) (y : UnitSphere) :
    |fderiv ℝ (outerExactGraphHeight ε c₀ Q H e) (t, θ, (y : Space)) (1, (0, 0), 0) + 1| ≤
      ε * M + ε ^ 2 * ((D + 1) * K) :=
  abs_outerExactGraphHeight_time_le h.Q_smooth h.H_smooth h.e_smooth hε h.size_nonneg hD _
    (h.Q_time t ht θ y) (fun h₀ ↦ h.e_bound t ht h₀ θ y) fun h₀ ↦ h.e_time t ht h₀ θ y

end OuterExactGraphData

/-- Section 4.1, (4.8), in the form used by `SeedTiltedTime`: for every bound `M` there is `ε₀ > 0`
such that for `ε ≤ ε₀` the corrected graphs with `ε K ≤ 1`, whose data bounds hold on `[sₗ, sᵤ]`
with `3 / 2` in this interval, are smooth and periodic, have `1 / 2 ≤ d_B ≤ 3 / 2` on `[sₗ, sᵤ]`,
lie within `ε² (2 M + 1)` of `1 - s + ε² c₀` there, and the graph `s = 3 / 2` is below `-1 / 4`. -/
theorem exists_outerExactGraph_threshold (M : ℝ) (hM : 0 ≤ M) :
    ∃ ε₀ > (0 : ℝ), ∀ {ε K c₀ sₗ sᵤ : ℝ} {Q : Phys → ℝ} {H : Angles × Space → ℝ} {e : Phys → ℝ},
      0 < ε → ε ≤ ε₀ → ε * K ≤ 1 → 3 / 2 ∈ Icc sₗ sᵤ → OuterExactGraphData M K ε c₀ sₗ sᵤ Q H e →
      let height := outerExactGraphHeight ε c₀ Q H e
      ContDiff ℝ ∞ height ∧ AcousticPhysicalPeriodic height ∧
      (∀ t ∈ Icc sₗ sᵤ, ∀ (θ : Angles) (y : UnitSphere),
        fderiv ℝ height (t, θ, (y : Space)) (1, (0, 0), 0) ∈ Icc (-(3 / 2) : ℝ) (-(1 / 2))) ∧
      (∀ t ∈ Icc sₗ sᵤ, TiltedGraphBound height ε c₀ (2 * M + 1) t) ∧
      ∀ (θ : Angles) (y : UnitSphere), height (3 / 2, θ, (y : Space)) < -(1 / 4 : ℝ) := by
  obtain ⟨D, hD₀, hD⟩ := exists_abs_deriv_smoothTransition_le
  let S := M + (D + 1) + 1
  have hS : 1 ≤ S := by simp only [S]; linarith only [hM, hD₀]
  refine ⟨1 / (16 * S), by positivity, ?_⟩
  intro ε K c₀ sₗ sᵤ Q H e hε hle hεK hsₗ h height
  have hεS : ε * S ≤ 1 / 16 := by
    have h₁ := mul_le_mul_of_nonneg_right hle (by linarith only [hS] : (0 : ℝ) ≤ S)
    have h₂ : 1 / (16 * S) * S = 1 / 16 := by field_simp
    linarith only [h₁, h₂]
  have hε₁ : ε ≤ 1 / 16 := (le_mul_of_one_le_right hε.le hS).trans hεS
  have hb (t : ℝ) (ht : t ∈ Icc sₗ sᵤ) (θ : Angles) (y : UnitSphere) :
      |height (t, θ, (y : Space)) - (1 - t + ε ^ 2 * c₀)| ≤ ε ^ 2 * (2 * M + 1) := by
    refine (h.tiltedGraphBound hε.le ht θ y).trans
      (mul_le_mul_of_nonneg_left ?_ (sq_nonneg ε))
    have h₁ : ε * M ≤ M := mul_le_of_le_one_left hM (by linarith only [hε₁])
    have h₂ : ε ^ 2 * K = ε * (ε * K) := by ring
    have h₃ : ε * (ε * K) ≤ ε * 1 := mul_le_mul_of_nonneg_left hεK hε.le
    linarith only [h₁, h₂, h₃, hε₁]
  refine ⟨h.contDiff_height, h.periodic_height, fun t ht θ y ↦ ?_, hb, fun θ y ↦ ?_⟩
  · have h₁ := h.abs_time_add_one_le hε hD ht θ y
    have h₂ : ε ^ 2 * ((D + 1) * K) = ε * (D + 1) * (ε * K) := by ring
    have h₃ : ε * (D + 1) * (ε * K) ≤ ε * (D + 1) * 1 :=
      mul_le_mul_of_nonneg_left hεK (by positivity)
    have h₄ : ε * M + ε * (D + 1) ≤ ε * S := by
      simp only [S]
      linarith only [hε]
    have h₅ := abs_le.mp (h₁.trans (show _ ≤ 1 / 2 by linarith only [h₂, h₃, h₄, hεS]))
    exact ⟨by linarith only [h₅.1], by linarith only [h₅.2]⟩
  · have h₁ := (abs_le.mp (hb (3 / 2) hsₗ θ y)).2
    have h₂ : ε ^ 2 * c₀ ≤ ε ^ 2 * M :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans h.c₀_bound) (sq_nonneg ε)
    have h₃ : ε ^ 2 * (3 * M + 1) ≤ 3 * (1 / 16) := by
      have h₄ : ε * M ≤ ε * S := mul_le_mul_of_nonneg_left (by simp only [S]; linarith only [hD₀]) hε.le
      nlinarith only [h₄, hεS, hε, hε₁, hM, mul_nonneg hε.le hM]
    linarith only [h₁, h₂, h₃]

end NLW

module

public import NLW.Radial.Implicit
public import NLW.Radial.Reversion
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A smooth fixed point of the finite radial series -/

public section

open Filter Metric Set
open scoped BigOperators ContDiff Topology

namespace NLW

private theorem exists_smooth_reciprocal_near_one :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ z, |z - 1| < 1 / 4 → g z = z⁻¹ := by
  let χ : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨fun z ↦ χ z * z⁻¹, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro z
    by_cases hz : z = 0
    · subst z
      have hzero : (0 : ℝ) ∉ tsupport (χ : ℝ → ℝ) := by
        rw [χ.tsupport_eq, Metric.mem_closedBall, Real.dist_eq]
        norm_num [χ]
      have hneigh : (tsupport (χ : ℝ → ℝ))ᶜ ∈ 𝓝 (0 : ℝ) :=
        (isClosed_tsupport _).isOpen_compl.mem_nhds hzero
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hneigh] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
    · exact χ.contDiff.contDiffAt.mul (contDiffAt_inv ℝ hz)
  · intro z hz
    have hball : z ∈ closedBall (1 : ℝ) χ.rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq]
      exact hz.le
    change χ z * z⁻¹ = z⁻¹
    rw [χ.one_of_mem_closedBall hball, one_mul]

/-- The finite radial series has a smooth positive fixed point through `(0, 1)`.
On the same parameter interval it is the only fixed point sufficiently close to `1`. -/
theorem exists_smooth_radialSeries_fixed_point (n : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ z : ℝ → ℝ, z 0 = 1 ∧ ContDiffOn ℝ ∞ z (Ioo (-ε) ε) ∧
      ∀ t, |t| < ε → 0 < z t ∧ z t = radialSeries n t (z t) ∧
        ∀ y, |y - 1| < ε → y = radialSeries n t y → z t = y := by
  obtain ⟨g, hg, hgrecip⟩ := exists_smooth_reciprocal_near_one
  let S (t z : ℝ) : ℝ :=
    ∑ i ∈ Finset.range (n + 1), (i.factorial : ℝ) * (2 * t * g z) ^ i
  let F (q : ℝ × ℝ) : ℝ := q.2 - S q.1 q.2
  have hS : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ S q.1 q.2) := by
    apply ContDiff.sum
    intro i _
    exact contDiff_const.mul
      (((contDiff_const.mul contDiff_fst).mul (hg.comp contDiff_snd)).pow i)
  have hF : ContDiff ℝ ∞ F := contDiff_snd.sub hS
  have hF0 (y : ℝ) : F (0, y) = y - 1 := by
    change y - S 0 y = y - 1
    congr 1
    unfold S
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      simp [zero_pow hi]
    · simp
  have hS_eq (t y : ℝ) (hy : |y - 1| < 1 / 4) : S t y = radialSeries n t y := by
    simp only [S, radialSeries, hgrecip y hy, div_eq_mul_inv]
  obtain ⟨z, hz0, hsmooth, δ, hδ, hroot⟩ :=
    exists_smooth_implicit_of_identity hF 1 hF0
  have hsmooth0 : ContDiffAt ℝ ∞ z 0 := mem_of_mem_nhds hsmooth
  have hzcont : ContinuousAt z 0 := hsmooth0.continuousAt
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), |z t - 1| < 1 / 4 :=
    (hzcont.sub continuousAt_const).abs.eventually_lt continuousAt_const (by norm_num [hz0])
  obtain ⟨r, hr, hlocal⟩ := Metric.eventually_nhds_iff.mp (hsmooth.and hnear)
  let ε := min (min δ r) (1 / 4)
  have heδ : ε ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have her : ε ≤ r := (min_le_left _ _).trans (min_le_right _ _)
  have hequarter : ε ≤ 1 / 4 := min_le_right _ _
  have he : 0 < ε := lt_min (lt_min hδ hr) (by norm_num)
  have hdetails {t : ℝ} (ht : |t| < ε) :
      ContDiffAt ℝ ∞ z t ∧ |z t - 1| < 1 / 4 :=
    hlocal (by simpa only [Real.dist_eq, sub_zero] using ht.trans_le her)
  refine ⟨ε, he, z, hz0, fun t ht ↦ (hdetails (abs_lt.mpr ht)).1.contDiffWithinAt, ?_⟩
  intro t ht
  have htz := (hdetails ht).2
  have hsol := hroot t (ht.trans_le heδ)
  refine ⟨?_, ?_, ?_⟩
  · linarith only [(abs_lt.mp htz).1]
  · have h := hsol.1
    change z t - S t (z t) = 0 at h
    rw [hS_eq _ _ htz] at h
    exact sub_eq_zero.mp h
  · intro y hy hyfix
    apply hsol.2 y (by simpa only [Real.norm_eq_abs] using hy.trans_le heδ)
    change y - S t y = 0
    rw [hS_eq _ _ (hy.trans_le hequarter), ← hyfix, sub_self]

end NLW

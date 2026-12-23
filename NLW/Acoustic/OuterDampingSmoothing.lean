module

public import NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.FinitePhysicalTensorSolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Smooth comparison potentials near a graph of finite regularity

Corollary 6.4, the limit `δ → 0`. The exact phase has finitely many derivatives at the fixed
parameters, while the comparison potential in the finite system is taken smooth. A graph of class
`C^k` on the lifted section, periodic in the angles, is approximated on a compact set by smooth
periodic functions together with its derivatives through order `k`.

The results summarized here hold under the hypotheses of `exists_smooth_periodic_approximation`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Convolution Topology

namespace NLW

local notation "P" => AcousticPhysicalSectionPoint

private abbrev smoothingMeasure : Measure P := Measure.addHaar

/-- A smooth nonnegative kernel of integral one supported in the ball of
radius `r`. -/
private structure SmoothingKernel (r : ℝ) (ψ : P → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  compact : HasCompactSupport ψ
  support_subset : support ψ ⊆ ball 0 r
  nonneg : ∀ x, 0 ≤ ψ x
  integral_eq_one : ∫ x, ψ x ∂smoothingMeasure = 1

private theorem exists_smoothingKernel {r : ℝ} (hr : 0 < r) : ∃ ψ, SmoothingKernel r ψ := by
  let φ : ContDiffBump (0 : P) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hpos : 0 < ∫ x, φ x ∂smoothingMeasure :=
    φ.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero φ.hasCompactSupport
      (fun x ↦ φ.nonneg) (x := 0)
      (by rw [φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le)]; exact one_ne_zero)
  let c := (∫ x, φ x ∂smoothingMeasure)⁻¹
  refine ⟨fun x ↦ c * φ x, contDiff_const.mul φ.contDiff, φ.hasCompactSupport.mul_left, ?_,
    fun x ↦ mul_nonneg (inv_pos.mpr hpos).le φ.nonneg, ?_⟩
  · intro x hx
    have h : x ∈ support φ := right_ne_zero_of_mul hx
    rwa [φ.support_eq] at h
  · rw [integral_const_mul]
    exact inv_mul_cancel₀ hpos.ne'

/-- Mollification with a small kernel approximates a compactly supported field
of class `C^k` uniformly with its derivatives through order `k`. -/
private theorem exists_mollification (k : ℕ) :
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (g : P → F),
      ContDiff ℝ k g → HasCompactSupport g → ∀ η > (0 : ℝ), ∃ r > (0 : ℝ), r ≤ 1 ∧
      ∀ ψ : P → ℝ, SmoothingKernel r ψ → ∀ x, ∀ i ≤ k,
        ‖iteratedFDeriv ℝ i (fun x ↦ (ψ
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, smoothingMeasure] g) x - g x) x‖ ≤ η := by
  have hzero (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (g : P → F)
      (hg : Continuous g) (hc : HasCompactSupport g) (η : ℝ) (hη : 0 < η) : ∃ r > (0 : ℝ),
      ∀ r' ≤ r, ∀ ψ : P → ℝ, SmoothingKernel r' ψ → ∀ x,
        ‖(ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, smoothingMeasure] g) x - g x‖ ≤ η := by
    obtain ⟨r, hr, h⟩ := Metric.uniformContinuous_iff.mp (hc.uniformContinuous_of_continuous hg)
      η hη
    refine ⟨r, hr, fun r' hr' ψ hψ x ↦ ?_⟩
    rw [← dist_eq_norm]
    exact dist_convolution_le hη.le hψ.support_subset hψ.nonneg hψ.integral_eq_one
      hg.aestronglyMeasurable fun y hy ↦ (h ((mem_ball.mp hy).trans_le hr')).le
  have key : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (g : P → F),
      ContDiff ℝ k g → HasCompactSupport g → ∀ η > (0 : ℝ), ∃ r > (0 : ℝ),
      ∀ r' ≤ r, ∀ ψ : P → ℝ, SmoothingKernel r' ψ → ∀ x, ∀ i ≤ k,
        ‖iteratedFDeriv ℝ i (fun x ↦ (ψ
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, smoothingMeasure] g) x - g x) x‖ ≤ η := by
    induction k with
    | zero =>
      intro F _ _ _ g hg hc η hη
      obtain ⟨r, hr, h⟩ := hzero F g hg.continuous hc η hη
      refine ⟨r, hr, fun r' hr' ψ hψ x i hi ↦ ?_⟩
      obtain rfl : i = 0 := Nat.le_zero.mp hi
      rw [norm_iteratedFDeriv_zero]
      exact h r' hr' ψ hψ x
    | succ k ih =>
      intro F _ _ _ g hg hc η hη
      obtain ⟨r₀, hr₀, h₀⟩ := hzero F g hg.continuous hc η hη
      obtain ⟨r₁, hr₁, h₁⟩ := ih (P →L[ℝ] F) (fderiv ℝ g)
        (hg.fderiv_right (by exact_mod_cast le_rfl)) (hc.fderiv ℝ) η hη
      refine ⟨min r₀ r₁, lt_min hr₀ hr₁, fun r' hr' ψ hψ x i hi ↦ ?_⟩
      have hg₁ : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
      cases i with
      | zero =>
        rw [norm_iteratedFDeriv_zero]
        exact h₀ r' (hr'.trans (min_le_left _ _)) ψ hψ x
      | succ i =>
        have hd : fderiv ℝ (fun x ↦ (ψ
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ, smoothingMeasure] g) x - g x) =
            fun x ↦ (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, smoothingMeasure] fderiv ℝ g) x -
              fderiv ℝ g x := by
          funext y
          have hconv := hc.hasFDerivAt_convolution_right (μ := smoothingMeasure)
            (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)
            hψ.smooth.continuous.locallyIntegrable hg₁ y
          rw [fderiv_fun_sub hconv.differentiableAt (hg₁.differentiable (by simp) y),
            hconv.fderiv]
          congr 1
        rw [← norm_iteratedFDeriv_fderiv, hd]
        exact h₁ r' (hr'.trans (min_le_right _ _)) ψ hψ x i (by omega)
  intro F _ _ _ g hg hc η hη
  obtain ⟨r, hr, h⟩ := key F g hg hc η hη
  exact ⟨min r 1, lt_min hr one_pos, min_le_right _ _, h _ (min_le_left _ _)⟩

/-- Corollary 6.4, the limit `δ → 0`: smooth periodic approximation on a compact set of the lifted
section, with all derivatives through the order of the graph. -/
theorem exists_smooth_periodic_approximation {k : ℕ} {G : P → ℝ} (hG : ContDiff ℝ k G)
    (hp : AcousticPhysicalPeriodic G) {S : Set P} (hS : IsCompact S) {η : ℝ} (hη : 0 < η) :
    ∃ f : P → ℝ, ContDiff ℝ ∞ f ∧ AcousticPhysicalPeriodic f ∧ ∀ x ∈ S, ∀ i ≤ k,
      ‖iteratedFDeriv ℝ i (fun x ↦ f x - G x) x‖ ≤ η := by
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall (0 : P)
  let R' := max R 0 + 2
  have hR'₀ : 0 < R' := by positivity
  let ζ : ContDiffBump (0 : P) := ⟨R', R' + 1, hR'₀, by linarith⟩
  let g : P → ℝ := fun x ↦ ζ x * G x
  have hζ : ContDiff ℝ k (fun x ↦ ζ x) := ζ.contDiff (n := (k : ℕ∞))
  have hg : ContDiff ℝ k g := hζ.mul hG
  have hgc : HasCompactSupport g := ζ.hasCompactSupport.mul_right
  obtain ⟨r, hr, hr₁, h⟩ := exists_mollification k ℝ g hg hgc η hη
  obtain ⟨ψ, hψ⟩ := exists_smoothingKernel hr
  let μ := smoothingMeasure
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let f : P → ℝ := ψ ⋆[L, μ] G
  refine ⟨f, ?_, ?_, ?_⟩
  · exact hψ.compact.contDiff_convolution_left L hψ.smooth hG.continuous.locallyIntegrable
  · intro i x
    change ∫ t, L (ψ t) (G (x + acousticPhysicalAnglePeriod i - t)) ∂μ =
      ∫ t, L (ψ t) (G (x - t)) ∂μ
    congr 1
    funext t
    rw [show x + acousticPhysicalAnglePeriod i - t = x - t + acousticPhysicalAnglePeriod i by abel,
      hp i (x - t)]
  · intro x hx i hi
    have hxR : ‖x‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_left _ _)
    have hloc : ∀ᶠ y in 𝓝 x, f y - G y = (ψ ⋆[L, μ] g) y - g y := by
      filter_upwards [ball_mem_nhds x one_pos] with y hy
      have hyx : ‖y‖ < max R 0 + 1 := by
        have h₁ := norm_le_norm_add_norm_sub' y x
        rw [mem_ball, dist_eq_norm] at hy
        linarith only [h₁, hy, hxR]
      have hone (z : P) (hz : ‖z‖ ≤ R') : g z = G z := by
        have h₁ : ζ z = 1 := ζ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hz)
        simp only [g, h₁, one_mul]
      have h₁ : f y = (ψ ⋆[L, μ] g) y := by
        change ∫ t, L (ψ t) (G (y - t)) ∂μ = ∫ t, L (ψ t) (g (y - t)) ∂μ
        congr 1
        funext t
        by_cases ht : ψ t = 0
        · simp only [ht, map_zero, zero_apply]
        · have hts' : ‖t‖ < 1 :=
            (mem_ball_zero_iff.mp (hψ.support_subset ht)).trans_le hr₁
          rw [hone (y - t)]
          have h₃ := norm_sub_le y t
          simp only [R']
          linarith only [h₃, hts', hyx]
      rw [h₁, hone y (by simp only [R']; linarith only [hyx])]
    have he : (fun y ↦ f y - G y) =ᶠ[𝓝 x] fun y ↦ (ψ ⋆[L, μ] g) y - g y := hloc
    rw [(he.iteratedFDeriv ℝ i).eq_of_nhds]
    exact h ψ hψ x i hi

end NLW

module

public import NLW.Scalar.WeylPolynomialTests

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Smooth approximation of a metric on the torus of phases

Appendix B.4, (B.19). The symbols of the calculus are smooth, whereas the coefficients of the trial
have finitely many derivatives. A field on the phases and the positions which vanishes at positions
outside a fixed ball is approximated by smooth fields, uniformly on the torus together with its
position derivatives, and the approximations vanish outside one larger ball.

* `norm_iteratedFDeriv_fixedRows_slice_le`: derivatives of a position slice.
* `exists_fixedRows_smoothing`: the approximation.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Convolution Topology

namespace NLW

/-- Restriction to a position slice does not increase the derivatives. -/
theorem norm_iteratedFDeriv_fixedRows_slice_le {P E F : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : P × E → F} {n : ℕ} (hf : ContDiff ℝ n f) (p : P) (y : E) :
    ‖iteratedFDeriv ℝ n (fun x ↦ f (p, x)) y‖ ≤ ‖iteratedFDeriv ℝ n f (p, y)‖ := by
  let L := ContinuousLinearMap.inr ℝ P E
  let g (z : P × E) := f ((p, 0) + z)
  have hg : ContDiff ℝ n g := hf.comp (contDiff_const.add contDiff_id)
  have he : (fun x ↦ f (p, x)) = g ∘ L := by
    funext x
    simp [g, L]
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ P E
  rw [he, L.iteratedFDeriv_comp_right hg y le_rfl]
  refine ((iteratedFDeriv ℝ n g (L y)).norm_compContinuousLinearMap_le (fun _ ↦ L)).trans ?_
  have hs : iteratedFDeriv ℝ n g (L y) = iteratedFDeriv ℝ n f (p, y) := by
    rw [iteratedFDeriv_comp_add_left]
    simp [L]
  rw [hs, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)

section Mollify

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A smooth nonnegative kernel of integral one supported in the ball of radius `r`. -/
private structure FixedRowsKernel (r : ℝ) (ψ : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  compact : HasCompactSupport ψ
  support_subset : support ψ ⊆ ball 0 r
  nonneg : ∀ x, 0 ≤ ψ x
  integral_eq_one : ∫ x, ψ x ∂(Measure.addHaar : Measure E) = 1

private theorem exists_fixedRowsKernel {r : ℝ} (hr : 0 < r) : ∃ ψ : E → ℝ, FixedRowsKernel r ψ := by
  let φ : ContDiffBump (0 : E) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hpos : 0 < ∫ x, φ x ∂(Measure.addHaar : Measure E) :=
    φ.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero φ.hasCompactSupport
      (fun x ↦ φ.nonneg) (x := 0)
      (by rw [φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le)]; exact one_ne_zero)
  refine ⟨fun x ↦ (∫ x, φ x ∂(Measure.addHaar : Measure E))⁻¹ * φ x, contDiff_const.mul φ.contDiff,
    φ.hasCompactSupport.mul_left, ?_, fun x ↦ mul_nonneg (inv_pos.mpr hpos).le φ.nonneg, ?_⟩
  · intro x hx
    have h : x ∈ support φ := right_ne_zero_of_mul hx
    rwa [φ.support_eq] at h
  · rw [integral_const_mul]
    exact inv_mul_cancel₀ hpos.ne'

/-- Convolution with a narrow kernel approximates a compactly supported field of class `C^k` with its
derivatives through order `k`. -/
private theorem exists_fixedRows_mollification (k : ℕ) :
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (g : E → F),
      ContDiff ℝ k g → HasCompactSupport g → ∀ η > (0 : ℝ), ∃ r > (0 : ℝ),
      ∀ r' ≤ r, ∀ ψ : E → ℝ, FixedRowsKernel r' ψ → ∀ x, ∀ i ≤ k,
        ‖iteratedFDeriv ℝ i (fun x ↦ (ψ
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, Measure.addHaar] g) x - g x) x‖ ≤ η := by
  have hzero (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (g : E → F)
      (hg : Continuous g) (hc : HasCompactSupport g) (η : ℝ) (hη : 0 < η) : ∃ r > (0 : ℝ),
      ∀ r' ≤ r, ∀ ψ : E → ℝ, FixedRowsKernel r' ψ → ∀ x,
        ‖(ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, Measure.addHaar] g) x - g x‖ ≤ η := by
    obtain ⟨r, hr, h⟩ := Metric.uniformContinuous_iff.mp (hc.uniformContinuous_of_continuous hg)
      η hη
    refine ⟨r, hr, fun r' hr' ψ hψ x ↦ ?_⟩
    rw [← dist_eq_norm]
    exact dist_convolution_le hη.le hψ.support_subset hψ.nonneg hψ.integral_eq_one
      hg.aestronglyMeasurable fun y hy ↦ (h ((mem_ball.mp hy).trans_le hr')).le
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
    obtain ⟨r₁, hr₁, h₁⟩ := ih (E →L[ℝ] F) (fderiv ℝ g)
      (hg.fderiv_right (by exact_mod_cast le_rfl)) (hc.fderiv ℝ) η hη
    refine ⟨min r₀ r₁, lt_min hr₀ hr₁, fun r' hr' ψ hψ x i hi ↦ ?_⟩
    have hg₁ : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
    cases i with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact h₀ r' (hr'.trans (min_le_left _ _)) ψ hψ x
    | succ i =>
      have hd : fderiv ℝ (fun x ↦ (ψ
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, Measure.addHaar] g) x - g x) =
          fun x ↦ (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, Measure.addHaar] fderiv ℝ g) x -
            fderiv ℝ g x := by
        funext y
        have hconv := hc.hasFDerivAt_convolution_right (μ := (Measure.addHaar : Measure E))
          (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)
          hψ.smooth.continuous.locallyIntegrable hg₁ y
        rw [fderiv_fun_sub hconv.differentiableAt (hg₁.differentiable (by simp) y),
          hconv.fderiv]
        congr 1
      rw [← norm_iteratedFDeriv_fderiv, hd]
      exact h₁ r' (hr'.trans (min_le_right _ _)) ψ hψ x i (by omega)

end Mollify

/-- Appendix B.4, (B.19): smooth approximation of a field which vanishes at positions outside a
ball. -/
theorem exists_fixedRows_smoothing {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {k : ℕ} {g : WeylPhaseAmbient × Space → F} (hg : ContDiff ℝ k g) {r : ℝ}
    (hr : ∀ p y, r ≤ ‖y‖ → g (p, y) = 0) {η : ℝ} (hη : 0 < η) :
    ∃ f : WeylPhaseAmbient × Space → F, ContDiff ℝ ∞ f ∧
      (∀ p y, r + 1 ≤ ‖y‖ → f (p, y) = 0) ∧
      ∀ p ∈ weylPhaseTorus, ∀ y, ∀ i ≤ k,
        ‖iteratedFDeriv ℝ i (fun x ↦ f (p, x) - g (p, x)) y‖ ≤ η := by
  let μ : Measure (WeylPhaseAmbient × Space) := Measure.addHaar
  obtain ⟨R, hR⟩ := isCompact_weylPhaseTorus.isBounded.subset_closedBall (0 : WeylPhaseAmbient)
  let R' := max R 0 + 1
  have hR'₀ : 0 < R' := by positivity
  let ζ : ContDiffBump (0 : WeylPhaseAmbient) := ⟨R', R' + 1, hR'₀, by linarith⟩
  let g₁ : WeylPhaseAmbient × Space → F := fun x ↦ ζ x.1 • g x
  have hζ : ContDiff ℝ k (fun x : WeylPhaseAmbient × Space ↦ ζ x.1) :=
    (ζ.contDiff (n := (k : ℕ∞))).comp contDiff_fst
  have hg₁ : ContDiff ℝ k g₁ := hζ.smul hg
  have hc₁ : HasCompactSupport g₁ := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : WeylPhaseAmbient) (R' + 1)).prod
        (isCompact_closedBall (0 : Space) r)) fun x hx ↦ ⟨?_, ?_⟩
    · have h : x.1 ∈ support ζ := left_ne_zero_of_smul hx
      rw [ζ.support_eq] at h
      exact ball_subset_closedBall h
    · rw [mem_closedBall_zero_iff]
      by_contra h
      exact right_ne_zero_of_smul hx (hr x.1 x.2 (not_le.mp h).le)
  obtain ⟨r₁, hr₁, h⟩ := exists_fixedRows_mollification k F g₁ hg₁ hc₁ η hη
  let s := min r₁ 1
  have hs : 0 < s := lt_min hr₁ one_pos
  obtain ⟨ψ, hψ⟩ := exists_fixedRowsKernel (E := WeylPhaseAmbient × Space) hs
  let L : ℝ →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℝ
  let f : WeylPhaseAmbient × Space → F := ψ ⋆[L, μ] g₁
  have hf : ContDiff ℝ ∞ f := hψ.compact.contDiff_convolution_left L
    hψ.smooth hg₁.continuous.locallyIntegrable
  refine ⟨f, hf, fun p y hy ↦ ?_, fun p hp y i hi ↦ ?_⟩
  · change ∫ t, L (ψ t) (g₁ ((p, y) - t)) ∂μ = 0
    refine integral_eq_zero_of_ae (.of_forall fun t ↦ ?_)
    by_cases ht : ψ t = 0
    · simp only [ht, map_zero, zero_apply, Pi.zero_apply]
    · have ht₁ : t ∈ ball (0 : WeylPhaseAmbient × Space) s :=
        hψ.support_subset ht
      have ht₂ : ‖t.2‖ < 1 := (norm_snd_le t).trans_lt
        ((mem_ball_zero_iff.mp ht₁).trans_le (min_le_right _ _))
      have h₃ : r ≤ ‖y - t.2‖ := by
        have := norm_sub_norm_le y t.2
        linarith
      have h₄ : g₁ ((p, y) - t) = 0 := by
        change ζ (p - t.1) • g (p - t.1, y - t.2) = 0
        rw [hr _ _ h₃, smul_zero]
      simp only [h₄, map_zero, Pi.zero_apply]
  · have hpR : ‖p‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp (hR hp)).trans (le_max_left _ _)
    have he : (fun x ↦ f (p, x) - g (p, x)) = fun x ↦ f (p, x) - g₁ (p, x) := by
      funext x
      have h₁ : ζ p = 1 := ζ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr (by
        change ‖p‖ ≤ max R 0 + 1
        linarith))
      change _ = f (p, x) - ζ p • g (p, x)
      rw [h₁, one_smul]
    rw [he]
    have hi' : ((i : ℕ) : ℕ∞ω) ≤ k := by exact_mod_cast hi
    refine (norm_iteratedFDeriv_fixedRows_slice_le (f := fun x ↦ f x - g₁ x)
      ((hf.of_le (by simp)).sub (hg₁.of_le hi')) p y).trans ?_
    exact h s (min_le_left _ _) ψ hψ (p, y) i hi

end NLW

module

public import NLW.Acoustic.VanishCloseFixedRowsData

import NLW.Scalar.WeylCompactCovector
import all NLW.Scalar.WindowFourierDecay
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform constants for smooth approximations of a metric

Appendix B.4, (B.19). A field of matrices with eight bounded position derivatives, supported in a
fixed ball, has rapidly decaying Fourier coefficients. The amplitudes of `φ` and `φ s`, where `s` is
the ratio of a smooth metric, are bounded by a constant which depends on the metric only through its
position derivatives through order eight.

* `exists_fixedRows_fourier_decay`: decay from eight derivatives.
* `exists_fixedRows_matrix_amp`: the Fourier coefficients of a matrix field.
* `exists_fixedRows_uniform`: the uniform constant of the weight.
-/

public section

noncomputable section

open Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform InnerProductSpace

namespace NLW

local notation "J" => japaneseBracket

/-- Eight bounded derivatives and a fixed support give decay of order eight. -/
theorem exists_fixedRows_fourier_decay (r : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Space → ℂ) (L : ℝ),
    ContDiff ℝ 8 f → (∀ y, r ≤ ‖y‖ → f y = 0) → (∀ n ≤ 8, ∀ y, ‖iteratedFDeriv ℝ n f y‖ ≤ L) →
      ∀ z, ‖𝓕 f z‖ ≤ C * L * (J z ^ (8 : ℕ))⁻¹ := by
  refine ⟨4112 * (9 * volume.real (closedBall (0 : Space) r)), by positivity, fun f L hf hs hL z ↦ ?_⟩
  have hsub : tsupport f ⊆ closedBall (0 : Space) r := closure_minimal (fun y hy ↦
    mem_closedBall_zero_iff.mpr (not_lt.mp fun h ↦ hy (hs y h.le))) isClosed_closedBall
  have h := norm_fourier_le_window_decay (isCompact_closedBall _ _) hf hsub hL z
  rwa [zpow_neg, show (8 : ℤ) = ((8 : ℕ) : ℤ) from rfl, zpow_natCast] at h

theorem hasCompactSupport_fixedRows {F : Type*} [Zero F] {r : ℝ} {f : Space → F}
    (hs : ∀ y, r ≤ ‖y‖ → f y = 0) : HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) r) fun y hy ↦
    mem_closedBall_zero_iff.mpr (not_lt.mp fun h ↦ hy (hs y h.le))

/-- The coordinates of a matrix field. -/
private def fixedRowsCoordinateCLM (i j : Fin 3) : (Space →L[ℝ] Space) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
    (ContinuousLinearMap.apply ℝ Space (EuclideanSpace.single j (1 : ℝ))))

private theorem norm_fixedRowsCoordinateCLM_le (i j : Fin 3) : ‖fixedRowsCoordinateCLM i j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ ?_
  change ‖((T (EuclideanSpace.single j (1 : ℝ)) i : ℝ) : ℂ)‖ ≤ 1 * ‖T‖
  rw [Complex.norm_real, one_mul]
  refine (PiLp.norm_apply_le _ i).trans ((T.le_opNorm _).trans (le_of_eq ?_))
  have h : ‖(EuclideanSpace.single j (1 : ℝ) : Space)‖ = 1 := by simp
  rw [h, mul_one]

/-- The Fourier coefficients of a matrix field supported in a ball, from its derivatives. -/
theorem exists_fixedRows_matrix_amp (r : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (W : Space → Space →L[ℝ] Space) (L : ℝ), ContDiff ℝ 8 W → (∀ y, r ≤ ‖y‖ → W y = 0) →
      (∀ n ≤ 8, ∀ y, ‖iteratedFDeriv ℝ n W y‖ ≤ L) → ∀ i j, FixedRowsAmp (C * L)
        fun z _ ↦ 𝓕 (fun y ↦ ((W y (EuclideanSpace.single j 1) i : ℝ) : ℂ)) z := by
  obtain ⟨C, hC, h⟩ := exists_fixedRows_fourier_decay r
  refine ⟨C, hC, fun W L hW hs hL i j ↦ ?_⟩
  let f : Space → ℂ := fun y ↦ ((W y (EuclideanSpace.single j 1) i : ℝ) : ℂ)
  have hf : ContDiff ℝ 8 f := (fixedRowsCoordinateCLM i j).contDiff.comp hW
  have hfs (y : Space) (hy : r ≤ ‖y‖) : f y = 0 := by
    change fixedRowsCoordinateCLM i j (W y) = 0
    rw [hs y hy, map_zero]
  have hi : Integrable f :=
    hf.continuous.integrable_of_hasCompactSupport (hasCompactSupport_fixedRows hfs)
  refine ⟨?_, fun z _ ↦ h f L hf hfs (fun n hn y ↦ ?_) z⟩
  · have hc : Continuous (𝓕 f) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (by exact continuous_inner) hi
    exact hc.measurable.comp measurable_fst
  · refine ((fixedRowsCoordinateCLM i j).norm_iteratedFDeriv_comp_left hW.contDiffAt
      (by exact_mod_cast hn)).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) (norm_fixedRowsCoordinateCLM_le i j)).trans ?_
    exact hL n hn y

theorem fixedRowsEntry_eq (A : Space →L[ℝ] Space) (i j : Fin 3) :
    fixedRowsEntry A i j = (A - ContinuousLinearMap.id ℝ Space) (EuclideanSpace.single j 1) i := by
  rw [fixedRowsEntry, sub_apply, ContinuousLinearMap.id_apply, PiLp.sub_apply]
  simp

section Uniform

variable {outer κ β a b₁ : ℝ} {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {φ : WeylTestAmbient → ℝ}

/-- The position derivatives of the metric ratio, from those of the metric. -/
private theorem exists_fixedRows_ratio_jets (hκ : 0 < κ) (L : ℝ) : ∃ D : ℝ, 0 ≤ D ∧
    ∀ (A : Space → Space →L[ℝ] Space), ContDiff ℝ 8 A → (∀ n ≤ 8, ∀ y, ‖iteratedFDeriv ℝ n A y‖ ≤ L) →
      ∀ d : Space, ‖d‖ ≤ 1 → ∀ n ≤ 8, ∀ y,
        ‖iteratedFDeriv ℝ n (fun y ↦ ((Real.sqrt (fixedRowsFloor κ (vanishCloseQuad (A y) d)) : ℝ) :
          ℂ)) y‖ ≤ D := by
  let L' := max L 1
  have hL' : 1 ≤ L' := le_max_right _ _
  let Θ : ℝ → ℂ := fun t ↦ ((Real.sqrt (fixedRowsFloor κ t) : ℝ) : ℂ)
  have hΘ : ContDiff ℝ ∞ Θ := Complex.ofRealCLM.contDiff.comp
    ((contDiff_fixedRowsFloor κ).sqrt fun t ↦ (fixedRowsFloor_pos hκ t).ne')
  have hbd (n : ℕ) : ∃ M, ∀ t ∈ Icc (-(L' + 1)) (L' + 1), ‖iteratedFDeriv ℝ n Θ t‖ ≤ M :=
    isCompact_Icc.exists_bound_of_continuousOn (hΘ.continuous_iteratedFDeriv (by simp)).continuousOn
  choose M hM using hbd
  let M' := ∑ n ∈ Finset.range 9, |M n|
  have hM' (n : ℕ) (hn : n ≤ 8) (t : ℝ) (ht : t ∈ Icc (-(L' + 1)) (L' + 1)) :
      ‖iteratedFDeriv ℝ n Θ t‖ ≤ M' :=
    ((hM n t ht).trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun n ↦ |M n|)
      (fun i _ ↦ abs_nonneg _) (Finset.mem_range.mpr (by omega)))
  have hM₀ : 0 ≤ M' := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  refine ⟨(Nat.factorial 8 : ℕ) * M' * L' ^ 8, by positivity, fun A hA hAL d hd n hn y ↦ ?_⟩
  let ℓ : (Space →L[ℝ] Space) →L[ℝ] ℝ :=
    (innerSL ℝ d).comp (ContinuousLinearMap.apply ℝ Space d)
  have hℓ : ‖ℓ‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ ?_
    change ‖⟪d, T d⟫_ℝ‖ ≤ 1 * ‖T‖
    refine (norm_inner_le_norm d _).trans ?_
    have h₁ := T.le_opNorm d
    have h₂ := norm_nonneg T
    have h₃ := norm_nonneg d
    calc
      ‖d‖ * ‖T d‖ ≤ 1 * (‖T‖ * 1) :=
        mul_le_mul hd (h₁.trans (mul_le_mul_of_nonneg_left hd h₂)) (norm_nonneg _) zero_le_one
      _ = _ := by ring
  let c := 1 - ‖d‖ ^ 2
  have hc : c ∈ Icc (0 : ℝ) 1 := by
    have h₃ := norm_nonneg d
    constructor
    · exact sub_nonneg.mpr (pow_le_one₀ h₃ hd)
    · exact sub_le_self _ (sq_nonneg _)
  let f : Space → ℝ := fun y ↦ ℓ (A y)
  have hf : ContDiff ℝ 8 f := ℓ.contDiff.comp hA
  have hfj (i : ℕ) (hi : i ≤ 8) : ‖iteratedFDeriv ℝ i f y‖ ≤ L' :=
    ((ℓ.norm_iteratedFDeriv_comp_left hA.contDiffAt (by exact_mod_cast hi)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hℓ)).trans ((hAL i hi y).trans (le_max_left _ _))
  let g : ℝ → ℂ := fun t ↦ Θ (t + c)
  have hg : ContDiff ℝ 8 g := (hΘ.of_le (by simp)).comp (contDiff_id.add contDiff_const)
  have he : (fun y ↦ ((Real.sqrt (fixedRowsFloor κ (vanishCloseQuad (A y) d)) : ℝ) : ℂ)) = g ∘ f := by
    funext y
    change _ = ((Real.sqrt (fixedRowsFloor κ (⟪d, A y d⟫_ℝ + (1 - ‖d‖ ^ 2))) : ℝ) : ℂ)
    rw [vanishCloseQuad, real_inner_comm]
  have hrange : f y + c ∈ Icc (-(L' + 1)) (L' + 1) := by
    have h₀ := hfj 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_le] at h₀
    exact ⟨by linarith [h₀.1, hc.1], by linarith [h₀.2, hc.2]⟩
  rw [he]
  have hn' : (n : ℕ∞ω) ≤ 8 := by exact_mod_cast hn
  refine (norm_iteratedFDeriv_comp_le hg hf hn' y (C := M') (D := L') (fun i hi ↦ ?_)
    (fun i hi₁ hi ↦ ?_)).trans ?_
  · rw [show iteratedFDeriv ℝ i g (f y) = iteratedFDeriv ℝ i Θ (f y + c) from
      iteratedFDeriv_comp_add_right i c (f y)]
    exact hM' i (hi.trans hn) _ hrange
  · exact (hfj i (hi.trans hn)).trans (le_self_pow₀ hL' (by omega))
  · refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ hM₀) (pow_le_pow_right₀ hL' hn) (by positivity)
      (by positivity)
    exact_mod_cast Nat.factorial_le hn

/-- Appendix B.4, (B.19): the amplitudes of `φ` and of `φ s` have a constant which depends on the
smooth metric only through a bound of its position derivatives through order eight. -/
theorem exists_fixedRows_uniform (hB : FixedRowsFrame outer κ β B) (hφ : ContDiff ℝ ∞ φ) (L : ℝ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ b : WeylPhaseAmbient × Space → Space →L[ℝ] Space, ContDiff ℝ ∞ b →
      (∀ p ∈ weylPhaseTorus, ∀ n ≤ 8, ∀ y, ‖iteratedFDeriv ℝ n (fun y ↦ b (p, y)) y‖ ≤ L) →
      ∀ H ∈ Ioc (0 : ℝ) 1, ∀ p ∈ weylPhaseTorus, ∀ n ≤ 1,
        FixedRowsAmp C₀ (fixedRowsAmplitude hB.outer_pos B (fixedRowsSymE κ b φ n) p H) := by
  have hκ := hB.pos
  obtain ⟨C₁, hC₁, h₁⟩ := exists_fixedRowsAmplitude_bounds hB.outer_pos hκ hB.smooth hB.lower
    (F := fun w ↦ φ w.2) (hφ.comp contDiff_snd)
  obtain ⟨C₂, hC₂, h₂⟩ := exists_fixedRows_fourier_decay (outer + 2)
  obtain ⟨D₂, hD₂, hr⟩ := exists_fixedRows_ratio_jets hκ L
  have hjet (j : ℕ) := exists_uniform_mixed_jet_compactWeylTestWithDirection
    isCompact_weylPhaseTorus (isCompact_closedBall (0 : Space) (outer + 1)) hκ hB.lower hB.smooth
    (contDiff_fixedRowsCutoff hB.outer_pos) (tsupport_fixedRowsCutoff hB.outer_pos)
    (Complex.ofRealCLM.contDiff.comp hφ) contDiff_fixedRowsLow (zero_lt_one : (0 : ℝ) < 1)
    (fun ξ hξ ↦ by
      have h := fixedRowsLow_eq_zero hξ
      rw [fixedRowsLow] at h
      rw [h, Complex.ofReal_zero, zero_pow two_ne_zero])
    (R := 2) (fun ξ hξ ↦ by
      have h := fixedRowsLow_eq_one hξ
      rw [fixedRowsLow] at h
      rw [h, Complex.ofReal_one, one_pow]) 0 j
  choose D hD hDb using hjet
  let D₁ := ∑ j ∈ Finset.range 9, D j
  have hD₁ : 0 ≤ D₁ := Finset.sum_nonneg fun j _ ↦ hD j
  have hj {p : WeylPhaseAmbient} (hp : p ∈ weylPhaseTorus) {H : ℝ} (hH : 0 ≤ H) (ξ : Space) (j : ℕ)
      (hj : j ≤ 8) (y : Space) :
      ‖iteratedFDeriv ℝ j (fixedRowsTest hB.outer_pos B φ p H ξ) y‖ ≤ D₁ := by
    have h := hDb j p hp H hH (max 1 (Real.log (1 / H))) (zero_lt_one.trans_le (le_max_left _ _)) ξ y
    rw [norm_iteratedFDeriv_zero, pow_zero, mul_one] at h
    exact h.trans (Finset.single_le_sum (fun j _ ↦ hD j) (Finset.mem_range.mpr (by omega)))
  refine ⟨C₁ + C₂ * (2 ^ 8 * D₁ * D₂), by positivity, fun b hb hbL H hH p hp n hn ↦ ?_⟩
  have hE₀ : fixedRowsSymE κ b φ 0 = φ := funext fun x ↦ by rw [fixedRowsSymE, pow_zero, mul_one]
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · rw [hE₀]
    exact (h₁ H hH p hp).1.mono (le_add_of_nonneg_right (by positivity))
  · obtain ⟨C₃, -, h₃⟩ := exists_fixedRowsAmplitude_bounds hB.outer_pos hκ hB.smooth hB.lower
      (F := fun w ↦ fixedRowsSymE κ b φ 1 w.2)
      ((hφ.mul ((contDiff_fixedRowsRatio hκ hb).pow 1)).comp contDiff_snd)
    refine ⟨(h₃ H hH p hp).1.measurable, fun z ξ ↦ ?_⟩
    let A : Space → Space →L[ℝ] Space := fun y ↦ b (p, y)
    have hA : ContDiff ℝ ∞ A := hb.comp (contDiff_const.prodMk contDiff_id)
    let d : Space := ‖ξ‖⁻¹ • ξ
    have hd : ‖d‖ ≤ 1 := by
      by_cases hξ : ξ = 0
      · simp only [d, hξ, smul_zero, norm_zero, zero_le_one]
      · exact (fixedRows_direction_norm hξ).le
    let g : Space → ℂ := fun y ↦ ((Real.sqrt (fixedRowsFloor κ (vanishCloseQuad (A y) d)) : ℝ) : ℂ)
    have hq : ContDiff ℝ ∞ fun y ↦ vanishCloseQuad (A y) d :=
      ((hA.clm_apply contDiff_const).inner ℝ contDiff_const).add contDiff_const
    have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp
      (((contDiff_fixedRowsFloor κ).comp hq).sqrt fun y ↦ (fixedRowsFloor_pos hκ _).ne')
    let f := fixedRowsTest hB.outer_pos B φ p H ξ
    have hT := slotCovTest_fixedRowsTest hB.outer_pos hκ hB.smooth (hB.lower p hp) hφ hH.1.le
    have he : fixedRowsTest hB.outer_pos B (fixedRowsSymE κ b φ 1) p H ξ = fun y ↦ f y * g y := by
      funext y
      simp only [f, fixedRowsTest_apply, fixedRowsSymE, pow_one]
      rw [show g y = ((fixedRowsRatio κ b (fixedRowsPoint B p H ξ y) : ℝ) : ℂ) from rfl]
      push_cast
      ring
    have hs (y : Space) (hy : outer + 2 ≤ ‖y‖) : f y * g y = 0 := by
      have hz : (graphSourceCutoff hB.outer_pos (lt_add_one outer) y : ℂ) = 0 := by
        by_contra h
        have := mem_closedBall_zero_iff.mp (tsupport_fixedRowsCutoff hB.outer_pos
          (subset_tsupport _ h))
        linarith
      simp only [f, fixedRowsTest_apply, Complex.ofReal_eq_zero.mp hz, zero_mul, mul_zero,
        Complex.ofReal_zero]
    have h8 : (8 : ℕ∞ω) ≤ ∞ := by simp
    have h := h₂ (fun y ↦ f y * g y) (2 ^ 8 * D₁ * D₂)
      (((hT.contDiff ξ).of_le h8).mul (hg.of_le h8)) hs (fun n hn y ↦ ?_) z
    · rw [fixedRowsAmplitude, he]
      refine h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁)
        (fixedRows_inv_nonneg z 8))
    · refine (norm_iteratedFDeriv_mul_le (hT.contDiff ξ) hg y (by simp)).trans ?_
      calc
        _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * D₁ * D₂ := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi' := Finset.mem_range.mp hi
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hj hp hH.1.le ξ i (by omega) y) (by positivity))
            (hr A (hA.of_le h8) (hbL p hp) d hd (n - i) (by omega) y) (norm_nonneg _) (by positivity)
        _ = 2 ^ n * D₁ * D₂ := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          congr 2
          exact_mod_cast Nat.sum_range_choose n
        _ ≤ _ := by
          have : (2 : ℝ) ^ n ≤ 2 ^ 8 := pow_le_pow_right₀ one_le_two hn
          gcongr

end Uniform

end NLW

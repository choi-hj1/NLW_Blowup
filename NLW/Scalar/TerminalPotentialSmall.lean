module

public import NLW.Scalar.TerminalCoefficient

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Quadratic smallness of the terminal potential

The last two backward pairs absorb the inverse-square size of the localized potential, giving the
second inequality in (9.43).
-/

public section

namespace NLW

open Filter MeasureTheory Set FourierTransform

/-- Uniform derivative bounds on the two localized spatial coefficients give
an inverse-square derivative bound on their scaled sum, with the same support. -/
theorem contDiff_terminal_potential_split {S : Set Space} (hS : IsClosed S)
    {H D₀ D₁ : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1) (hD₁ : 0 ≤ D₁)
    {u₀ u₁ : Space → ℂ} (h₀ : ContDiff ℝ 8 u₀) (h₁ : ContDiff ℝ 8 u₁)
    (hs₀ : tsupport u₀ ⊆ S) (hs₁ : tsupport u₁ ⊆ S)
    (hd₀ : ∀ n : ℕ, n ≤ 8 → ∀ x, ‖iteratedFDeriv ℝ n u₀ x‖ ≤ D₀)
    (hd₁ : ∀ n : ℕ, n ≤ 8 → ∀ x, ‖iteratedFDeriv ℝ n u₁ x‖ ≤ D₁) :
    let k := H ^ (-2 : ℤ) • u₀ + u₁
    ContDiff ℝ 8 k ∧ tsupport k ⊆ S ∧
      ∀ n : ℕ, n ≤ 8 → ∀ x, ‖iteratedFDeriv ℝ n k x‖ ≤ (D₀ + D₁) * H ^ (-2 : ℤ) := by
  intro k
  have hscaled : ContDiff ℝ 8 (H ^ (-2 : ℤ) • u₀) := h₀.const_smul (H ^ (-2 : ℤ))
  refine ⟨hscaled.add h₁, ?_, ?_⟩
  · apply closure_minimal _ hS
    intro x hx
    by_contra hnot
    have hu₀ : u₀ x = 0 := by
      by_contra hu
      exact hnot (hs₀ (subset_closure hu))
    have hu₁ : u₁ x = 0 := by
      by_contra hu
      exact hnot (hs₁ (subset_closure hu))
    exact hx (by simp [k, hu₀, hu₁])
  · intro n hn x
    have hn' : (n : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hn
    have hg₀ := h₀.of_le hn'
    have hscale : 1 ≤ H ^ (-2 : ℤ) := by
      change 1 ≤ (H ^ (2 : ℕ))⁻¹
      exact (one_le_inv₀ (pow_pos hH 2)).2 (pow_le_one₀ hH.le hH₁)
    have hnonneg : 0 ≤ H ^ (-2 : ℤ) := zero_le_one.trans hscale
    change ‖iteratedFDeriv ℝ n (H ^ (-2 : ℤ) • u₀ + u₁) x‖ ≤ _
    rw [iteratedFDeriv_add (hscaled.of_le hn') (h₁.of_le hn'), Pi.add_apply,
      iteratedFDeriv_const_smul_apply hg₀.contDiffAt]
    calc
      _ ≤ H ^ (-2 : ℤ) * ‖iteratedFDeriv ℝ n u₀ x‖ + ‖iteratedFDeriv ℝ n u₁ x‖ := by
        simpa only [norm_smul, Real.norm_of_nonneg hnonneg] using
          norm_add_le (H ^ (-2 : ℤ) • iteratedFDeriv ℝ n u₀ x) (iteratedFDeriv ℝ n u₁ x)
      _ ≤ H ^ (-2 : ℤ) * D₀ + D₁ := by
        exact add_le_add (mul_le_mul_of_nonneg_left (hd₀ n hn x) hnonneg) (hd₁ n hn x)
      _ ≤ (D₀ + D₁) * H ^ (-2 : ℤ) := by
        rw [add_mul, mul_comm D₀]
        exact add_le_add le_rfl (le_mul_of_one_le_right hD₁ hscale)

/-- The second terminal estimate for the Fourier transform of
`χ (H⁻² V₀ + W₀) z`. Uniform spatial bounds through order eight on the two
localized coefficients give the cubic Fourier moment. The input norms are
the solution terms of the last two backward pairs. Both the full fourth-order
comparison profile and the actual source norm gain two powers of the initial scale. -/
theorem exists_terminal_potential_sourceX_le {S : Set Space} (hS : IsCompact S)
    {D₀ D₁ B : ℝ} (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {h δ γ aStar : ℝ} {A t : ℕ → ℝ}
      (_hh : 0 < h) (_hδ : 0 < δ) (_haStar : Real.log h / δ ≤ aStar)
      (_ht : ∀ i, 0 < t i) (_hA : Tendsto A atTop atTop)
      {χ : Space → ℂ} (_hχ : Measurable χ)
      {V₀ W₀ z : ℝ → Space → ℂ} (_hV₀ : Measurable (Function.uncurry V₀))
      (_hW₀ : Measurable (Function.uncurry W₀)) (_hz : Measurable (Function.uncurry z)),
    let H := sourceScheduleScale h δ
    let f := smoothLevelLimit γ (δ / 32) A t
    let U := backwardWaveWeight h δ γ A t
    let μ := volume.restrict (Ioi aStar)
    let ρ := μ.prod (volume : Measure Space)
    let b := fun (j l : ℤ) (p : ℝ × Space) ↦ U l p.1 • (japaneseBracket p.2 ^ j • z p.1 p.2)
    let k := fun a x ↦ χ x * ((H a ^ (-2 : ℤ)) • V₀ a x + W₀ a x)
    let E := fun p : ℝ × Space ↦ 𝓕 (fun x ↦ k p.1 x * 𝓕⁻ (z p.1) x) p.2
    (∀ᵐ a ∂μ,
      (ContDiff ℝ 8 (fun x ↦ χ x * V₀ a x) ∧ tsupport (fun x ↦ χ x * V₀ a x) ⊆ S ∧
        ∀ n : ℕ, n ≤ 8 → ∀ x, ‖iteratedFDeriv ℝ n (fun y ↦ χ y * V₀ a y) x‖ ≤ D₀) ∧
      (ContDiff ℝ 8 (fun x ↦ χ x * W₀ a x) ∧ tsupport (fun x ↦ χ x * W₀ a x) ⊆ S ∧
        ∀ n : ℕ, n ≤ 8 → ∀ x, ‖iteratedFDeriv ℝ n (fun y ↦ χ y * W₀ a y) x‖ ≤ D₁)) →
    ∀ {W : ℝ × Space → ℝ}, Measurable W →
      (∀ᵐ p ∂ρ, 0 ≤ W p ∧ W p ≤ Real.exp (f p.1)) → ∀ F : ℝ × Space → ℂ,
      MemLp (b (-1) (-4)) 2 ρ →
      lpNorm (b (-1) (-4)) 2 ρ ≤ B * sourceX ρ H f W F →
      MemLp (b 3 16) 2 ρ →
      lpNorm (b 3 16) 2 ρ ≤ B * sourceX ρ H f W F →
      Measurable E ∧
      (∀ᵐ a ∂μ, (∀ᵐ ξ : Space, Integrable (fun η ↦ 𝓕 (k a) η * z a (ξ - η))) ∧
        (fun ξ ↦ E (a, ξ)) = complexConvolution (𝓕 (k a)) (z a)) ∧
      MemLp (joinedErrorProfile H f E) 2 ρ ∧
      lpNorm (joinedErrorProfile H f E) 2 ρ ≤ C * H aStar ^ 2 * sourceX ρ H f W F ∧
      MemLp (sourceX0Profile H W E) 2 ρ ∧ MemLp (sourceHighProfile H f E) 2 ρ ∧
      sourceX ρ H f W E ≤ C * H aStar ^ 2 * sourceX ρ H f W F := by
  obtain ⟨M, hM, hpotential⟩ := exists_terminal_coefficient_potential_bound hS
  have hD : 0 ≤ D₀ + D₁ := add_nonneg hD₀ hD₁
  let K := 16 * (M * (D₀ + D₁)) * B
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hM hD)) hB
  refine ⟨2 * K, mul_nonneg zero_le_two hK, ?_⟩
  intro h δ γ aStar A t hh hδ haStar ht hA χ hχ V₀ W₀ z hV₀ hW₀ hz
    H f U μ ρ b k E hcoeff W hW hWle F hm₁ hb₁ hm₃ hb₃
  have hH : Measurable H :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable
  have hk : Measurable (Function.uncurry k) :=
    (hχ.comp measurable_snd).mul
      ((((hH.comp measurable_fst).pow_const (-2 : ℤ)).smul hV₀).add hW₀)
  have hder : ∀ᵐ a ∂μ, ContDiff ℝ 8 (k a) ∧ tsupport (k a) ⊆ S ∧
      ∀ n : ℕ, n ≤ 8 → ∀ x, ‖iteratedFDeriv ℝ n (k a) x‖ ≤ (D₀ + D₁) * H a ^ (-2 : ℤ) := by
    filter_upwards [hcoeff, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi]
      with a ha halt
    have hHa : 0 < H a := mul_pos hh (Real.exp_pos _)
    have hHa₁ : H a ≤ 1 := by
      apply (Real.log_nonpos_iff hHa.le).1
      have hlog := log_inv_sourceScheduleScale hh (δ := δ) a
      rw [Real.log_inv, Real.log_inv] at hlog
      have htime := (div_le_iff₀ hδ).1 (haStar.trans (mem_Ioi.mp halt).le)
      linarith only [hlog, htime]
    have heq : k a =
        H a ^ (-2 : ℤ) • (fun x ↦ χ x * V₀ a x) + (fun x ↦ χ x * W₀ a x) := by
      funext x
      simp only [k, Pi.add_apply, Pi.smul_apply, mul_add, Complex.real_smul, mul_left_comm]
    rw [heq]
    exact contDiff_terminal_potential_split hS.isClosed hHa hHa₁ hD₁
      ha.1.1 ha.2.1 ha.1.2.1 ha.2.2.1 ha.1.2.2 ha.2.2.2
  obtain ⟨_, hE, hphysical, hmJ, hbJ, _, _, _, _, hX⟩ :=
    hpotential hh hδ haStar ht hA hD hk hz hder hm₁ hb₁ hm₃ hb₃
  obtain ⟨hm₀, hm₃', hbX⟩ := hX W hW hWle
  refine ⟨hE, ?_, hmJ, ?_, hm₀, hm₃', ?_⟩
  · exact hphysical.mono fun _ ⟨_, _, _, _, _, _, hkern, hconv, _⟩ ↦ ⟨hkern, hconv⟩
  · exact hbJ.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hK (by norm_num)) (sq_nonneg _))
      (add_nonneg lpNorm_nonneg lpNorm_nonneg))
  · simpa only [K, mul_assoc] using hbX

end NLW

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Ordinary differential equations with a bounded energy

Appendix B.2: the solution of a smooth finite system exists in both directions as long as the bound
of its energy on the rate of change allows.
-/

public section

namespace NLW

open Set
open scoped Topology ContDiff NNReal

/-- The coordinates are cut at the level `ρ`. -/
private noncomputable def clamp {ι : Type*} (ρ : ℝ) (z : ι → ℝ) (i : ι) : ℝ := max (-ρ) (min ρ (z i))

section Clamp

variable {ι : Type*} [Fintype ι] {ρ : ℝ}

private theorem clamp_mem (hρ : 0 ≤ ρ) (z : ι → ℝ) : clamp ρ z ∈ Metric.closedBall (0 : ι → ℝ) ρ := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hρ]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith only [hρ]) (min_le_left _ _)⟩

private theorem clamp_eq {z : ι → ℝ} (hz : ‖z‖ ≤ ρ) : clamp ρ z = z := by
  funext i
  have h := abs_le.mp ((norm_le_pi_norm z i).trans hz)
  unfold clamp
  rw [min_eq_right h.2, max_eq_right h.1]

private theorem lipschitz_clamp (ρ : ℝ) : LipschitzWith 1 (clamp (ι := ι) ρ) := by
  refine LipschitzWith.of_dist_le_mul fun z z' ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  refine le_trans ?_ (dist_le_pi_dist z z' i)
  rw [Real.dist_eq, Real.dist_eq]
  unfold clamp
  have h₁ := abs_max_sub_max_le_max (-ρ) (min ρ (z i)) (-ρ) (min ρ (z' i))
  have h₂ := abs_min_sub_min_le_max ρ (z i) ρ (z' i)
  rw [sub_self, abs_zero] at h₁ h₂
  exact h₁.trans (max_le (abs_nonneg _) (h₂.trans (max_le (abs_nonneg _) le_rfl)))

end Clamp

/-- A smooth finite system with an energy `G`. While `G ≤ E` the state stays in
a fixed ball and the energy changes at a rate at most `C`. If the initial energy
is less than `E - C δ`, the solution exists for `|t - t₀| ≤ δ`. -/
theorem exists_ode_of_energy {ι : Type*} [Fintype ι] {Ψ : ℝ × (ι → ℝ) → ι → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    {G : ℝ × (ι → ℝ) → ℝ} (hG : Differentiable ℝ G) {t₀ δ C E ρ : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (z₀ : ι → ℝ) (h₀ : G (t₀, z₀) + C * δ < E)
    (hρ : ∀ t, |t - t₀| ≤ δ → ∀ z, G (t, z) ≤ E → ‖z‖ ≤ ρ)
    (hrate : ∀ t, |t - t₀| ≤ δ → ∀ z, G (t, z) ≤ E → |fderiv ℝ G (t, z) (1, Ψ (t, z))| ≤ C) :
    ∃ z : ℝ → ι → ℝ, z t₀ = z₀ ∧ ∀ t, |t - t₀| ≤ δ →
      HasDerivAt z (Ψ (t, z t)) t ∧ G (t, z t) ≤ E := by
  have hself : |t₀ - t₀| ≤ δ := by rw [sub_self, abs_zero]; exact hδ.le
  have hG₀ : G (t₀, z₀) ≤ E := by
    have := mul_nonneg hC hδ.le
    linarith only [h₀, this]
  have hρ₀ : 0 ≤ ρ := (norm_nonneg _).trans (hρ t₀ hself z₀ hG₀)
  set I := Icc (t₀ - 2 * δ) (t₀ + 2 * δ) with hI
  have ht₀ : t₀ ∈ I := ⟨by linarith only [hδ], by linarith only [hδ]⟩
  have hcomp : IsCompact (I ×ˢ Metric.closedBall (0 : ι → ℝ) ρ) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨L, hL⟩ := hcomp.exists_bound_of_continuousOn hΨ.continuous.continuousOn
  have hdΨ : Continuous fun p ↦ fderiv ℝ Ψ p := hΨ.continuous_fderiv (by simp)
  obtain ⟨K, hK⟩ := hcomp.exists_bound_of_continuousOn hdΨ.continuousOn
  let f : ℝ → (ι → ℝ) → ι → ℝ := fun t z ↦ Ψ (t, clamp ρ z)
  have hlip (t : ℝ) (ht : t ∈ I) : LipschitzWith K.toNNReal (f t) := by
    have h₁ : LipschitzOnWith K.toNNReal (fun z ↦ Ψ (t, z)) (Metric.closedBall 0 ρ) := by
      refine Convex.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le (𝕜 := ℝ)
        (f' := fun z ↦ (fderiv ℝ Ψ (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ (ι → ℝ)))
        (fun z _ ↦ ?_) (fun z hz ↦ ?_) (convex_closedBall _ _)
      · have h₂ := (hΨ.differentiable (by simp) (t, z)).hasFDerivAt
        exact (h₂.comp z (hasFDerivAt_prodMk_right t z)).hasFDerivWithinAt
      · rw [← NNReal.coe_le_coe, coe_nnNorm]
        have h₂ := hK (t, z) ⟨ht, hz⟩
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        refine (mul_le_of_le_one_right (norm_nonneg _)
          (ContinuousLinearMap.norm_inr_le_one ℝ ℝ (ι → ℝ))).trans (h₂.trans ?_)
        exact Real.le_coe_toNNReal K
    refine LipschitzWith.of_dist_le_mul fun z z' ↦ ?_
    have h₂ := h₁.dist_le_mul _ (clamp_mem hρ₀ z) _ (clamp_mem hρ₀ z')
    have h₃ := (lipschitz_clamp (ι := ι) ρ).dist_le_mul z z'
    rw [NNReal.coe_one, one_mul] at h₃
    exact h₂.trans (mul_le_mul_of_nonneg_left h₃ (NNReal.coe_nonneg _))
  have hpic : IsPicardLindelof f (tmin := t₀ - 2 * δ) (tmax := t₀ + 2 * δ) ⟨t₀, ht₀⟩ z₀
      (L.toNNReal * (2 * δ).toNNReal) 0 L.toNNReal K.toNNReal := by
    refine ⟨fun t ht ↦ (hlip t ht).lipschitzOnWith, fun z _ ↦ ?_, fun t ht z _ ↦ ?_, ?_⟩
    · exact (hΨ.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    · exact (hL (t, clamp ρ z) ⟨ht, clamp_mem hρ₀ z⟩).trans (Real.le_coe_toNNReal L)
    · push_cast
      rw [Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * δ), sub_zero]
      refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (NNReal.coe_nonneg _)
      · change t₀ + 2 * δ - t₀ ≤ _
        linarith only
      · change t₀ - (t₀ - 2 * δ) ≤ _
        linarith only
  obtain ⟨z, hz₀, hz⟩ := hpic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hzd (t : ℝ) (ht : |t - t₀| < 2 * δ) : HasDerivAt z (f t (z t)) t := by
    rw [abs_lt] at ht
    exact (hz t ⟨by linarith only [ht.1], by linarith only [ht.2]⟩).hasDerivAt
      (Icc_mem_nhds (by linarith only [ht.1]) (by linarith only [ht.2]))
  have hgd (t : ℝ) (ht : |t - t₀| < 2 * δ) : HasDerivAt (fun t ↦ G (t, z t))
      (fderiv ℝ G (t, z t) (1, f t (z t))) t :=
    (hG (t, z t)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hzd t ht))
  -- The energy bound in one direction.
  let C' := C + (E - G (t₀, z₀) - C * δ) / (2 * δ)
  have hCC : C < C' := by
    have : 0 < (E - G (t₀, z₀) - C * δ) / (2 * δ) := div_pos (by linarith only [h₀]) (by positivity)
    dsimp only [C']
    linarith only [this]
  have hC' : G (t₀, z₀) + C' * δ ≤ E := by
    have e : C' * δ = C * δ + (E - G (t₀, z₀) - C * δ) / 2 := by
      dsimp only [C']
      field_simp
    rw [e]
    linarith only [h₀]
  have hdir (σ : ℝ) (hσ : |σ| = 1) : ∀ s ∈ Icc 0 δ, G (t₀ + σ * s, z (t₀ + σ * s)) ≤ E := by
    have habs (s : ℝ) (hs : 0 ≤ s) : |t₀ + σ * s - t₀| = s := by
      rw [add_sub_cancel_left, abs_mul, hσ, one_mul, abs_of_nonneg hs]
    have hd (s : ℝ) (hs : s ∈ Icc 0 δ) : HasDerivAt (fun s ↦ G (t₀ + σ * s, z (t₀ + σ * s)))
        (fderiv ℝ G (t₀ + σ * s, z (t₀ + σ * s)) (1, f (t₀ + σ * s) (z (t₀ + σ * s))) * σ) s := by
      have h₁ : HasDerivAt (fun s ↦ t₀ + σ * s) σ s := by
        simpa using ((hasDerivAt_id s).const_mul σ).const_add t₀
      exact (hgd (t₀ + σ * s) (by rw [habs s hs.1]; linarith only [hs.2, hδ])).comp s h₁
    have hle := image_le_of_deriv_right_lt_deriv_boundary (B := fun s ↦ G (t₀, z₀) + C' * s)
      (B' := fun _ ↦ C') (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hd s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt)
      (by simp only [mul_zero, add_zero, hz₀, le_refl])
      (fun s ↦ by simpa using ((hasDerivAt_id s).const_mul C').const_add (G (t₀, z₀)))
      fun s hs heq ↦ by
        have h₁ : G (t₀ + σ * s, z (t₀ + σ * s)) ≤ E := by
          rw [heq]
          have := mul_le_mul_of_nonneg_left hs.2.le (hC.trans hCC.le)
          linarith only [this, hC']
        have h₂ : |t₀ + σ * s - t₀| ≤ δ := by rw [habs s hs.1]; exact hs.2.le
        have h₃ := hrate _ h₂ _ h₁
        have h₄ : f (t₀ + σ * s) (z (t₀ + σ * s)) = Ψ (t₀ + σ * s, z (t₀ + σ * s)) := by
          dsimp only [f]
          rw [clamp_eq (hρ _ h₂ _ h₁)]
        rw [h₄]
        refine lt_of_le_of_lt ((le_abs_self _).trans ?_) hCC
        rw [abs_mul, hσ, mul_one]
        exact h₃
    intro s hs
    refine (hle hs).trans ?_
    have := mul_le_mul_of_nonneg_left hs.2 (hC.trans hCC.le)
    linarith only [this, hC']
  refine ⟨z, hz₀, fun t ht ↦ ?_⟩
  have hGt : G (t, z t) ≤ E := by
    rcases le_total t₀ t with h | h
    · have := hdir 1 abs_one (t - t₀) ⟨by linarith only [h], (le_abs_self _).trans ht⟩
      rwa [one_mul, add_sub_cancel] at this
    · have := hdir (-1) (by rw [abs_neg, abs_one]) (t₀ - t)
        ⟨by linarith only [h], by rw [abs_sub_comm] at ht; exact (le_abs_self _).trans ht⟩
      have e : t₀ + -1 * (t₀ - t) = t := by ring
      rwa [e] at this
  refine ⟨?_, hGt⟩
  have h := hzd t (by linarith only [ht, hδ])
  dsimp only [f] at h
  rwa [clamp_eq (hρ t ht _ hGt)] at h

end NLW

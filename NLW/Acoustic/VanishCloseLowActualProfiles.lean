module

public import NLW.Acoustic.VanishCloseLowActualFrame

import all NLW.Acoustic.VanishCloseLowActualDilated
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Periodic profiles at the fast angle

Lemma A.7. A smooth function of the fast angle and the frequency, periodic in the angle and with
compact support in the frequency, is a family of profiles which is uniform in the angle.

* `VanishCloseLowActualPeriodic`: the class of functions.
* `VanishCloseLowActualPeriodic.scaling`: the derivative `κ ∂_κ` preserves the class.
* `VanishCloseLowActualPeriodic.exists_profile`: the uniform profiles.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

/-- Smooth functions of the angle and the frequency which are periodic in the angle and vanish at
frequencies beyond `Λ`. -/
structure VanishCloseLowActualPeriodic (Λ : ℝ) (G : ℝ × ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ G
  periodic : ∀ θ κ, G (θ + Real.pi, κ) = G (θ, κ)
  support : ∀ θ κ, Λ < |κ| → G (θ, κ) = 0

/-- The derivative `κ ∂_κ G` of a function of the angle and the frequency. -/
@[expose] def vanishCloseLowActualScaling (G : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℂ :=
  x.2 * fderiv ℝ G x (0, 1)

namespace VanishCloseLowActualPeriodic

variable {Λ : ℝ} {G : ℝ × ℝ → ℂ}

theorem hasDerivAt (h : VanishCloseLowActualPeriodic Λ G) {θ κ : ℝ → ℝ} {θ' κ' a : ℝ}
    (hθ : HasDerivAt θ θ' a) (hκ : HasDerivAt κ κ' a) :
    HasDerivAt (fun t ↦ G (θ t, κ t))
      (θ' * fderiv ℝ G (θ a, κ a) (1, 0) + κ' * fderiv ℝ G (θ a, κ a) (0, 1)) a := by
  have h₁ := (h.smooth.differentiable (by simp) (θ a, κ a)).hasFDerivAt.comp_hasDerivAt a
    (hθ.prodMk hκ)
  refine h₁.congr_deriv ?_
  have h₂ : ((θ', κ') : ℝ × ℝ) = θ' • (1, 0) + κ' • (0, 1) := by ext <;> simp
  rw [h₂, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]

/-- The scaling derivative preserves the class. -/
theorem scaling (h : VanishCloseLowActualPeriodic Λ G) :
    VanishCloseLowActualPeriodic Λ (vanishCloseLowActualScaling G) := by
  refine ⟨(Complex.ofRealCLM.contDiff.comp contDiff_snd).mul
    ((h.smooth.fderiv_right (by simp)).clm_apply contDiff_const), fun θ κ ↦ ?_, fun θ κ hκ ↦ ?_⟩
  · have he : (fun x : ℝ × ℝ ↦ G (x + (Real.pi, 0))) = G := by
      funext x
      have := h.periodic x.1 x.2
      simpa only [Prod.add_def, add_zero] using this
    have h₁ : fderiv ℝ G ((θ, κ) + (Real.pi, 0)) = fderiv ℝ G (θ, κ) := by
      rw [← fderiv_comp_add_right (𝕜 := ℝ) (f := G) (x := (θ, κ)) (Real.pi, 0), he]
    rw [Prod.mk_add_mk, add_zero] at h₁
    simp only [vanishCloseLowActualScaling, h₁]
  · have he : G =ᶠ[𝓝 (θ, κ)] fun _ ↦ 0 := by
      have hc : Continuous fun x : ℝ × ℝ ↦ |x.2| := by fun_prop
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hκ)] with x hx
      exact h.support x.1 x.2 hx
    have h₁ : fderiv ℝ G (θ, κ) = 0 := he.fderiv_eq.trans (fderiv_const_apply 0)
    rw [vanishCloseLowActualScaling, h₁]
    exact mul_zero _

/-- The functions of the class give uniform profiles along any fast angle. -/
theorem exists_profile (h : VanishCloseLowActualPeriodic Λ G) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {θ : ℝ → ℝ}, Measurable θ →
      VanishCloseLowActualProfile Λ B fun t κ ↦ G (θ t, κ) := by
  have hs (θ : ℝ) : ContDiff ℝ ∞ fun κ ↦ G (θ, κ) :=
    h.smooth.comp (contDiff_const.prodMk contDiff_id)
  let S := Icc (0 : ℝ) Real.pi ×ˢ Icc (-Λ) Λ
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hle (n : ℕ) (θ κ : ℝ) :
      ‖iteratedFDeriv ℝ n (fun κ ↦ G (θ, κ)) κ‖ ≤ ‖iteratedFDeriv ℝ n G (θ, κ)‖ := by
    have h₁ : ContDiff ℝ ∞ fun x : ℝ × ℝ ↦ G (x + (θ, 0)) :=
      h.smooth.comp (contDiff_id.add contDiff_const)
    have h₂ := norm_iteratedFDeriv_comp_clm_le h₁ (.inr ℝ ℝ ℝ)
      (ContinuousLinearMap.norm_inr_le_one ..) n κ
    have h₃ : (fun κ : ℝ ↦ G (ContinuousLinearMap.inr ℝ ℝ ℝ κ + (θ, 0))) = fun κ ↦ G (θ, κ) := by
      funext κ
      simp
    rw [h₃, iteratedFDeriv_comp_add_right] at h₂
    refine h₂.trans_eq ?_
    congr 3
    simp
  have hb (n : ℕ) : ∃ B : ℝ, ∀ x ∈ S, ‖iteratedFDeriv ℝ n G x‖ ≤ B :=
    hS.exists_bound_of_continuousOn
      (h.smooth.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
  choose B hB using hb
  have hB₀ (n : ℕ) : 0 ≤ max (B n) 0 := le_max_right _ _
  refine ⟨∑ n ∈ Finset.range 15, max (B n) 0, Finset.sum_nonneg fun n _ ↦ hB₀ n,
    fun {θ} hθ ↦ ⟨fun t ↦ hs (θ t), ?_, fun t n hn κ ↦ ?_, fun t κ hκ ↦
      h.support _ _ (hκ.trans_le (le_abs_self κ))⟩⟩
  · exact h.smooth.continuous.measurable.comp ((hθ.comp measurable_fst).prodMk measurable_snd)
  · by_cases hκ : κ ∈ Icc (-Λ) Λ
    · have hper : Periodic (fun θ κ ↦ G (θ, κ)) Real.pi := fun θ ↦ funext (h.periodic θ)
      obtain ⟨θ', hθ', he⟩ := hper.exists_mem_Ico₀ Real.pi_pos (θ t)
      rw [he]
      exact ((hle n θ' κ).trans ((hB n _ ⟨⟨hθ'.1, hθ'.2.le⟩, hκ⟩).trans (le_max_left _ _))).trans
        (Finset.single_le_sum (f := fun n ↦ max (B n) 0) (fun n _ ↦ hB₀ n)
          (Finset.mem_range.2 (Nat.lt_succ_of_le hn)))
    · have h₁ : Λ < |κ| := by
        by_contra hc
        exact hκ (abs_le.1 (not_lt.1 hc))
      have he : (fun κ ↦ G (θ t, κ)) =ᶠ[𝓝 κ] fun _ ↦ 0 := by
        filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds h₁)] with x hx
        exact h.support _ x hx
      have hz : iteratedFDeriv ℝ n (fun _ : ℝ ↦ (0 : ℂ)) κ = 0 := by simp
      rw [(he.iteratedFDeriv ℝ n).eq_of_nhds, hz, norm_zero]
      exact Finset.sum_nonneg fun n _ ↦ hB₀ n

end VanishCloseLowActualPeriodic

theorem VanishCloseLowActualCutoff.periodic_frame {p : ℕ} {P g : ℝ → ℝ} {hP : Continuous P}
    {hg : Continuous g} {χ ζ : ℝ → ℝ} {Λ : ℝ} (h : VanishCloseLowActualCutoff p hP hg χ ζ Λ)
    (i : Bool) (j : Fin 2) :
    VanishCloseLowActualPeriodic Λ (vanishCloseLowActualFrame p hP hg χ i j) :=
  ⟨h.smooth i j, h.periodic i j, h.support i j⟩

theorem VanishCloseLowActualCutoff.periodic_quotient {p : ℕ} {P g : ℝ → ℝ} {hP : Continuous P}
    {hg : Continuous g} {χ ζ : ℝ → ℝ} {Λ : ℝ} (h : VanishCloseLowActualCutoff p hP hg χ ζ Λ) :
    VanishCloseLowActualPeriodic Λ fun x ↦ (ζ x.2 : ℂ) :=
  ⟨Complex.ofRealCLM.contDiff.comp (h.smooth_quotient.comp contDiff_snd), fun _ _ ↦ rfl,
    fun _ κ hκ ↦ by rw [h.support_quotient κ hκ, Complex.ofReal_zero]⟩

end NLW

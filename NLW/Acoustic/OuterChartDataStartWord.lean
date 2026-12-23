module

public import NLW.Acoustic.OuterChartDataLayerMatch
public import NLW.Acoustic.OuterChartDataLayerData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The size of the initial potential of the outgoing difference

Section 4.4, the matching at `s₀ = ε² R₀`. On the section `r = R₀ = n + 2` the potential of the
transition layer minus the outgoing potential, cut off in the slow position, is `O(ε⁴)` with all
coordinate derivatives. The constant depends on the family of charts, on `n` and on the number of
derivatives.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

variable {P : Type*} {N Λ : ℕ} {ε : P → ℝ} {lam : P → ℝ × ℝ → ℝ}
  {Y₂ Y₁ Y : P → Set (ℝ × ℝ)} {χ χ₂ heat : P → ℝ × ℝ → ℝ} {E : OuterChartEntry P}
  {f Q₀ : P → InwardTraceParameters → ℝ} {c₀ ℓ : ℝ} {X : OuterChartTransition P} {e : ℕ → ℝ}

/-- The initial potential of the difference is at most `C ε⁴` in all words of coordinate derivatives of length at most
`m`, on all charts with `ε ≤ e n`. The numbers `e n` are at most the thresholds of the transition layers, and the
cutoffs `χ₂` vanish outside of the sets `Y₁ i`. -/
theorem OuterChartArrival.startPotential_word_le (H : OuterChartArrival N Λ ε lam Y₁ Y χ heat E f)
    (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (hX : OuterChartTransitionBounds ε Y Q₀ c₀ X)
    (he : ∀ n, e n ≤ X.threshold n) (h₂ : OuterChartCutoffs Y₂ Y₁ χ₂) (ℓ : ℝ) (n m : ℕ) : ∃ C ≥ (0 : ℝ),
      ∀ i (hi : ε i ≤ e n) (x : InwardTraceParameters) (u : List BootLetter), u.length ≤ m →
        |outerChartWord outerChartDirection u (outerChartStartPotential N Λ ε lam Y₁ χ χ₂ heat E f ℓ X e
          ⟨(n, i), hi⟩) x| ≤ C * ε i ^ 4 := by
  have hY₁ := H.isOpen
  obtain ⟨μ, ρ, hμ, hμb, hρ, hgap⟩ := H.full_gap hN hΛ hX ℓ he n
  let v : {i // ε i ≤ X.threshold n} → P := Subtype.val
  have h₂' := h₂.reindex v
  have hY₁' (i : {i // ε i ≤ X.threshold n}) : IsOpen (Y₁ i.1) := hY₁ i.1
  have hμ₁ : OuterChartSlabBounded (fun i : {i // ε i ≤ X.threshold n} ↦ Y₁ i.1) fun i z ↦ μ i z.1 := fun k ↦
    (outerChart_jetBounded_univ (fun i ↦ (hμ i).comp contDiff_fst) (fun k ↦ by
      obtain ⟨C, hC⟩ := hμb k
      refine ⟨C, fun i z ↦ ?_⟩
      have h := outerChart_norm_iteratedFDeriv_affine_le (hμ i)
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)) (ContinuousLinearMap.opNorm_le_bound _
          zero_le_one fun q ↦ by
            rw [one_mul]
            exact norm_fst_le q) 0 k z
      simp only [add_zero, ContinuousLinearMap.coe_fst'] at h
      exact h.trans (hC i z.1)) k).mono_set (fun _ ↦ subset_univ _) fun _ ↦ subset_univ _
  have hρ₁ : OuterChartSlabBounded (fun i : {i // ε i ≤ X.threshold n} ↦ Y₁ i.1) ρ := fun k ↦
    (hρ k).mono_set (fun i _ hz ↦ H.subset i.1 hz) fun i _ hz ↦ H.subset i.1 hz
  obtain ⟨Cm, hCm, hCmb⟩ := outerChart_word_bounded
    (fun i ↦ h₂'.contDiff_cut hY₁' i ((hμ₁ 0).1 i)) (h₂'.cut_bounded hY₁' hμ₁) m
  obtain ⟨Cq, hCq, hCqb⟩ := outerChart_word_bounded
    (fun i ↦ h₂'.contDiff_cut hY₁' i ((hρ₁ 0).1 i)) (h₂'.cut_bounded hY₁' hρ₁) m
  refine ⟨Cm + Cq, add_nonneg hCm hCq, fun i hi x u hu ↦ ?_⟩
  have hε := H.entry.small i
  let i₀ : {i // ε i ≤ X.threshold n} := ⟨i, hi.trans (he n)⟩
  let F₁ := outerChartCut (χ₂ i) fun z ↦ μ i₀ z.1
  let F₂ := outerChartCut (χ₂ i) (ρ i₀)
  have hF₁ : ContDiff ℝ ∞ F₁ := h₂'.contDiff_cut hY₁' i₀ ((hμ₁ 0).1 i₀)
  have hF₂ : ContDiff ℝ ∞ F₂ := h₂'.contDiff_cut hY₁' i₀ ((hρ₁ 0).1 i₀)
  have heq : outerChartStartPotential N Λ ε lam Y₁ χ χ₂ heat E f ℓ X e ⟨(n, i), hi⟩ =
      fun z ↦ ε i ^ 4 * F₁ z + ε i ^ 5 * F₂ z := by
    funext z
    change χ₂ i z.1 * outerChartPotentialGap N Λ ε lam Y₁ χ heat E f ℓ X e ⟨(n, i), hi⟩ (outerChartStart n, z) =
      ε i ^ 4 * (χ₂ i z.1 * μ i₀ z.1) + ε i ^ 5 * (χ₂ i z.1 * ρ i₀ z)
    by_cases hz : z.1 ∈ Y₁ i
    · have h₁ : outerChartPotentialGap N Λ ε lam Y₁ χ heat E f ℓ X e ⟨(n, i), hi⟩ (outerChartStart n, z) = _ :=
        hgap i hi z hz
      rw [h₁]
      ring
    · rw [(h₂.eq_zero i _ hz).eq_of_nhds]
      ring
  have h₁ := congrFun (outerChartWord_add (δ := outerChartDirection) (f := fun z ↦ ε i ^ 4 * F₁ z)
    (g := fun z ↦ ε i ^ 5 * F₂ z) (contDiff_const.mul hF₁) (contDiff_const.mul hF₂) u) x
  rw [outerChartWord_const_mul (ε i ^ 4) hF₁ u, outerChartWord_const_mul (ε i ^ 5) hF₂ u] at h₁
  rw [heq, h₁]
  have h₃ : |outerChartWord outerChartDirection u F₁ x| ≤ Cm := hCmb i₀ x u hu
  have h₄ : |outerChartWord outerChartDirection u F₂ x| ≤ Cq := hCqb i₀ x u hu
  have h₅ : ε i ^ 5 ≤ ε i ^ 4 := pow_le_pow_of_le_one hε.1.le hε.2 (by norm_num)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (pow_pos hε.1 4), abs_of_pos (pow_pos hε.1 5)]
  calc _ ≤ ε i ^ 4 * Cm + ε i ^ 4 * Cq := add_le_add (mul_le_mul_of_nonneg_left h₃ (pow_pos hε.1 4).le)
        (mul_le_mul h₅ h₄ (abs_nonneg _) (pow_pos hε.1 4).le)
    _ = _ := by ring

end NLW

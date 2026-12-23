module

public import NLW.Scalar.FrozenSequence
public import NLW.Scalar.PairExtension

/-! # Frozen covariance for generators on a domain

The frozen test uses only the generator on the evolving vector and the adjoint
on the tested vector. Compatible values have a pointwise bounded realization
that preserves the applied product defect on the integration interval.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Elementwise Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

local notation "⟪" u ", " v "⟫" => inner ℂ u v
local notation "μ[" a "," b "]" => volume.restrict (Ioc a b)
local notation "Op" => E →L[ℂ] E
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ

omit [CompleteSpace E] in
/-- A linear generator and a formal adjoint on submodules give compatible values on
any pair of domain vectors. The domain maps may be unbounded in the ambient norm. -/
theorem pair_compatibility_of_linearMap {D D' : Submodule ℂ E}
    (A : D →ₗ[ℂ] E) (A' : D' →ₗ[ℂ] E)
    (hdual : ∀ (x : D) (z : D'), ⟪(z : E), A x⟫ = ⟪A' z, (x : E)⟫)
    (y : D) (u : D') :
    ⟪(u : E), A y⟫ = ⟪A' u, (y : E)⟫ ∧
      ((y : E) = 0 → A y = 0) ∧ ((u : E) = 0 → A' u = 0) := by
  refine ⟨hdual y u, ?_, ?_⟩
  · intro hy
    rw [show y = 0 from Subtype.ext hy, map_zero]
  · intro hu
    rw [show u = 0 from Subtype.ext hu, map_zero]

/-- On each prescribed set, choose a bounded operator with the given generator and
adjoint values. The operators are chosen independently at each point. -/
theorem exists_bounded_substitute_on {ι τ : Type*} {s : ι → Set τ}
    {y u v w : ι → τ → E}
    (h : ∀ i t, t ∈ s i →
      ⟪u i t, v i t⟫ = ⟪w i t, y i t⟫ ∧
        (y i t = 0 → v i t = 0) ∧ (u i t = 0 → w i t = 0)) :
    ∃ G : ι → τ → Op, ∀ i t, t ∈ s i →
      G i t (y i t) = v i t ∧ (G i t).adjoint (u i t) = w i t := by
  classical
  have hex i t : ∃ G : Op, t ∈ s i → G (y i t) = v i t ∧ G.adjoint (u i t) = w i t := by
    by_cases ht : t ∈ s i
    · obtain ⟨hdual, hy, hu⟩ := h i t ht
      obtain ⟨G, hGy, hGu, _⟩ := exists_rankOne_add_rankOne_apply_adjoint_apply hdual hy hu
      exact ⟨G, fun _ ↦ ⟨hGy, hGu⟩⟩
    · exact ⟨0, fun ht' ↦ (ht ht').elim⟩
  choose G hG using hex
  exact ⟨G, hG⟩

/-- Matching the two prescribed values preserves the vector-valued product defect
at the tested vector. -/
theorem frozen_product_defect_eq_of_apply_adjoint_apply {G Q L T : Op} {y v w : E}
    (hy : G y = v) (hu : G.adjoint (Q y) = w) :
    G.adjoint (Q y) + Q (G y) - (L - T) y = w + Q v - (L - T) y := by
  rw [hy, hu]

/-- The frozen matrix test vanishes for a generator specified by its action on the
evolving vector and its adjoint action on the tested vector. Duality and the two zero
conditions are needed on each closed interval. The exact product defect is transferred
almost everywhere for the interval measure, so the generator requires no measurability
or uniform bound. -/
theorem frozen_test_of_matrix_pairing_tendsto_of_domain_actions
    {X : Type*} [TopologicalSpace X]
    (Λ : C(X, Mat) →ₗ[ℝ] ℝ) (q qθ A B : C(X, Mat))
    (hB : B = qθ + (star A * q + q * A))
    {Q T L : ℕ → ℝ → Op}
    {a b : ℕ → ℝ} (hab : ∀ n, a n ≤ b n) {H H' : ℕ → ℝ → ℝ}
    {Y F v w : ℕ → ℝ → E}
    {δ : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hδ : ∀ n, 0 ≤ δ n)
    (hδlim : Tendsto δ atTop (𝓝 0))
    (hH : ∀ n t, t ∈ uIcc (a n) (b n) → HasDerivAt (H n) (H' n t) t)
    (hH₀ : ∀ n t, t ∈ uIcc (a n) (b n) → H n t ≠ 0)
    (hweights : ∀ n t, t ∈ Ioc (a n) (b n) → |H n t| ≤ δ n ∧ |H' n t| ≤ δ n)
    (hHmeas : ∀ n, AEStronglyMeasurable (H n) (μ[a n,b n]))
    (hH'meas : ∀ n, AEStronglyMeasurable (H' n) (μ[a n,b n]))
    (hY₂ : ∀ n, MemLp (Y n) 2 (μ[a n,b n])) (hF₂ : ∀ n, MemLp (F n) 2 (μ[a n,b n]))
    (hsize : ∀ n, lpNorm (Y n) 2 (μ[a n,b n]) ≤ K ∧ lpNorm (F n) 2 (μ[a n,b n]) ≤ K)
    (hquantize_q : ∃ M : ℝ, 0 ≤ M ∧ ∀ n,
      AEStronglyMeasurable (Q n) (μ[a n,b n]) ∧ ∀ t ∈ Ioc (a n) (b n), ‖Q n t‖ ≤ M)
    (hquantize_B : ∃ M : ℝ, 0 ≤ M ∧ ∀ n,
      AEStronglyMeasurable (L n) (μ[a n,b n]) ∧ ∀ t ∈ Ioc (a n) (b n), ‖L n t‖ ≤ M)
    (hcompat : ∀ n t, t ∈ uIcc (a n) (b n) →
      ⟪Q n t (Y n t), v n t⟫ = ⟪w n t, Y n t⟫ ∧
        (Y n t = 0 → v n t = 0) ∧ (Q n t (Y n t) = 0 → w n t = 0))
    (hevol : ∀ n t, t ∈ uIcc (a n) (b n) → HasDerivAt (Y n)
      ((H n t)⁻¹ • v n t + F n t) t)
    (hproducts :
      let d := fun n t ↦ w n t + Q n t (v n t) - (L n t - T n t) (Y n t)
      (∀ n, MemLp (d n) 2 (μ[a n,b n])) ∧
        Tendsto (fun n ↦ lpNorm (d n) 2 (μ[a n,b n])) atTop (𝓝 0))
    (htest :
      ∃ (R : ℕ → ℝ → Op) (N : ℝ), 0 ≤ N ∧
        (∀ n, AEStronglyMeasurable (R n) (μ[a n,b n])) ∧
        (∀ n t, t ∈ Ioc (a n) (b n) → ‖R n t‖ ≤ N) ∧
        (∀ n t, t ∈ uIcc (a n) (b n) → HasDerivAt (Q n) ((H n t)⁻¹ • T n t + R n t) t) ∧
        Tendsto (fun n ↦ ‖⟪Y n (b n), H n (b n) • Q n (b n) (Y n (b n))⟫ -
          ⟪Y n (a n), H n (a n) • Q n (a n) (Y n (a n))⟫‖) atTop (𝓝 0))
    (hpairing : Tendsto (fun n ↦ (∫ t in a n..b n, ⟪Y n t, L n t (Y n t)⟫).re)
      atTop (𝓝 (Λ B))) : Λ B = 0 := by
  obtain ⟨G, hG⟩ := exists_bounded_substitute_on hcompat
  have hevolG n t (ht : t ∈ uIcc (a n) (b n)) :
      HasDerivAt (Y n) ((H n t)⁻¹ • G n t (Y n t) + F n t) t := by
    rw [(hG n t ht).1]
    exact hevol n t ht
  refine frozen_test_of_matrix_pairing_tendsto Λ q qθ A B hB hab hK hδ hδlim hH hH₀
    hweights hHmeas hH'meas hY₂ hF₂ hsize hquantize_q hquantize_B hevolG ?_ htest hpairing
  let d := fun n t ↦ w n t + Q n t (v n t) - (L n t - T n t) (Y n t)
  let dG := fun n t ↦ (G n t).adjoint (Q n t (Y n t)) + Q n t (G n t (Y n t)) -
    (L n t - T n t) (Y n t)
  change (∀ n, MemLp (dG n) 2 (μ[a n,b n])) ∧
    Tendsto (fun n ↦ lpNorm (dG n) 2 (μ[a n,b n])) atTop (𝓝 0)
  have hdefect n : dG n =ᵐ[μ[a n,b n]] d n :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by
      obtain ⟨hy, hu⟩ := hG n t (Icc_subset_uIcc (Ioc_subset_Icc_self ht))
      exact frozen_product_defect_eq_of_apply_adjoint_apply hy hu
  obtain ⟨hd₂, hdlim⟩ := hproducts
  refine ⟨fun n ↦ (memLp_congr_ae (hdefect n)).2 (hd₂ n), ?_⟩
  have hnorm n : lpNorm (dG n) 2 (μ[a n,b n]) = lpNorm (d n) 2 (μ[a n,b n]) := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_congr_ae (hdefect n)]
  simpa only [hnorm] using hdlim

end NLW

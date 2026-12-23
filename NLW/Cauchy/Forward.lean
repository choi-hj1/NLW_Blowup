module

public import NLW.Statement
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Forward solutions from ordinary time derivatives -/

public section

open Set
open scoped ContDiff

namespace NLW

/-- On a set with unique derivatives, two within derivatives agree with two ordinary
derivatives when the function is twice continuously differentiable on an open superset. -/
theorem derivWithin_derivWithin_eq_deriv_deriv_of_contDiffOn {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} {s U : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hU : IsOpen U) (hsU : s ⊆ U)
    (hf : ContDiffOn ℝ 2 f U) {t : ℝ} (ht : t ∈ s) :
    derivWithin (derivWithin f s) s t = deriv (deriv f) t := by
  have hfirst : EqOn (derivWithin f s) (deriv f) s := fun r hr =>
    ((hf.differentiableOn (by simp)).differentiableAt
      (hU.mem_nhds (hsU hr))).derivWithin (hs r hr)
  have hderiv : ContDiffOn ℝ 1 (deriv f) U := hf.deriv_of_isOpen hU le_rfl
  have hsecond : DifferentiableAt ℝ (deriv f) t :=
    (hderiv.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hsU ht))
  exact (derivWithin_congr hfirst (hfirst ht)).trans (hsecond.derivWithin (hs t ht))

/-- A field smooth on the open slab `(-b, b) × Space` is a forward solution if it
satisfies the ordinary wave equation on `[0, b)` and the Cauchy data at time zero. -/
theorem isForwardSolution_of_contDiffOn {p : ℕ} {u₀ u₁ : Space → ℝ} {b : ℝ}
    {w : ℝ → Space → ℝ} (hb : 0 < b)
    (hw : ContDiffOn ℝ ∞ (Function.uncurry w) (Ioo (-b) b ×ˢ univ))
    (hdata : ∀ x, w 0 x = u₀ x ∧ deriv (w · x) 0 = u₁ x)
    (heq : ∀ t ∈ Ico 0 b, ∀ x,
      deriv (deriv (w · x)) t - Laplacian.laplacian (w t) x + w t x ^ p = 0) :
    IsForwardSolution p u₀ u₁ b w := by
  have hsub : Ico 0 b ⊆ Ioo (-b) b := fun _ ht =>
    ⟨(neg_lt_zero.mpr hb).trans_le ht.1, ht.2⟩
  have hslice (x : Space) : ContDiffOn ℝ ∞ (w · x) (Ioo (-b) b) := by
    have hmap : MapsTo (fun t : ℝ => (t, x)) (Ioo (-b) b) (Ioo (-b) b ×ˢ univ) :=
      fun _ ht => ⟨ht, mem_univ x⟩
    exact hw.comp (contDiff_id.prodMk contDiff_const).contDiffOn hmap
  have hunique := uniqueDiffOn_Ico (0 : ℝ) b
  refine ⟨hb, hw.mono (fun _ hz => ⟨hsub hz.1, hz.2⟩), ?_, ?_⟩
  · intro x
    have hzero : 0 ∈ Ico (0 : ℝ) b := ⟨le_rfl, hb⟩
    have hd : DifferentiableAt ℝ (w · x) 0 :=
      ((hslice x).differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds (hsub hzero))
    exact ⟨(hdata x).1, (hd.derivWithin (hunique 0 hzero)).trans (hdata x).2⟩
  · intro t ht x
    change derivWithin (derivWithin (w · x) (Ico 0 b)) (Ico 0 b) t -
      Laplacian.laplacian (w t) x + w t x ^ p = 0
    rw [derivWithin_derivWithin_eq_deriv_deriv_of_contDiffOn hunique isOpen_Ioo hsub
      ((hslice x).of_le (by simp)) ht]
    exact heq t ht x

/-- A globally smooth field satisfying the ordinary wave equation on `[0, b)` and the
Cauchy data at time zero is a forward solution. -/
theorem isForwardSolution_of_contDiff {p : ℕ} {u₀ u₁ : Space → ℝ} {b : ℝ}
    {w : ℝ → Space → ℝ} (hb : 0 < b) (hw : ContDiff ℝ ∞ (Function.uncurry w))
    (hdata : ∀ x, w 0 x = u₀ x ∧ deriv (w · x) 0 = u₁ x)
    (heq : ∀ t ∈ Ico 0 b, ∀ x,
      deriv (deriv (w · x)) t - Laplacian.laplacian (w t) x + w t x ^ p = 0) :
    IsForwardSolution p u₀ u₁ b w :=
  isForwardSolution_of_contDiffOn hb hw.contDiffOn hdata heq

end NLW

end

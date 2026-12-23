module

public import NLW.Acoustic.OuterFlatCauchyTrig

import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Limits of smooth periodic functions

Appendix B.2: a sequence of smooth periodic functions whose derivatives of each order converge
uniformly has a smooth periodic limit, and the derivatives converge to those of the limit.
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

/-- The coordinates as continuous linear functions. -/
@[expose] noncomputable def flatCoordL (l : BootLetter) : FlatPoint →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := flatCoord l
      map_add' := flatCoord_add l
      map_smul' := flatCoord_smul l }

theorem flatCoordL_apply (l : BootLetter) (x : FlatPoint) : flatCoordL l x = flatCoord l x := rfl

/-- A linear functional in terms of its values on the coordinate directions. -/
theorem flat_functional_eq (L : FlatPoint →L[ℝ] ℝ) : L = ∑ l, L (flatDir l) • flatCoordL l := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have h : v = ∑ l, flatCoord l v • flatDir l := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two]
    exact flatDir_sum v
  conv_lhs => rw [h, map_sum]
  rw [sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, smul_apply, flatCoordL_apply, smul_eq_mul, smul_eq_mul, mul_comm]

/-- The derivative in terms of the coordinate derivatives. -/
theorem fderiv_flat_eq (f : FlatPoint → ℝ) (x : FlatPoint) :
    fderiv ℝ f x = ∑ l, flatWord [l] f x • flatCoordL l := flat_functional_eq _

theorem sum_flatCoordL_dir (g : BootLetter → ℝ) (l : BootLetter) :
    (∑ m, g m • flatCoordL m) (flatDir l) = g l := by
  rw [sum_apply]
  refine (Finset.sum_eq_single l (fun m _ hm ↦ ?_) fun h ↦ absurd (Finset.mem_univ l) h).trans ?_
  · rw [smul_apply, flatCoordL_apply, flatCoord_dir, ite_eq_right hm, smul_zero]
  · rw [smul_apply, flatCoordL_apply, flatCoord_dir, ite_eq_left rfl,
      smul_eq_mul, mul_one]

/-- Functions `G w` which are the coordinate derivatives of each other. -/
theorem isFlat_of_words {G : List BootLetter → FlatPoint → ℝ}
    (h : ∀ w x, HasFDerivAt (G w) (∑ l, G (l :: w) x • flatCoordL l) x)
    (hp : ∀ l x, G [] (x + flatDir l) = G [] x) :
    IsFlat (G []) ∧ ∀ w, flatWord w (G []) = G w := by
  have hsm (n : ℕ) : ∀ w, ContDiff ℝ n (G w) := by
    induction n with
    | zero =>
      exact fun w ↦ contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x ↦ (h w x).continuousAt)
    | succ n ih =>
      intro w
      refine contDiff_succ_iff_hasFDerivAt.mpr ⟨fun x ↦ ∑ l, G (l :: w) x • flatCoordL l, ?_, h w⟩
      exact ContDiff.sum fun l _ ↦ (ih (l :: w)).smul contDiff_const
  refine ⟨⟨contDiff_infty.mpr fun n ↦ hsm n [], hp⟩, fun w ↦ ?_⟩
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [flatWord_cons, ih]
    funext x
    change fderiv ℝ (G w) x (flatDir l) = _
    rw [(h w x).fderiv, sum_flatCoordL_dir]

/-- A sequence of families of smooth periodic functions which is uniformly
Cauchy with all derivatives converges in the same sense to such a family. -/
theorem exists_flat_limit {T : Type*} {I : Set T} {f : ℕ → T → FlatPoint → ℝ}
    (hf : ∀ N t, IsFlat (f N t)) (hc : ∀ k, ∃ F : ℕ → ℝ, Tendsto F atTop (𝓝 0) ∧
      ∀ N m, N ≤ m → ∀ t ∈ I, FlatSup k (fun x ↦ f m t x - f N t x) (F N)) :
    ∃ g : T → FlatPoint → ℝ, (∀ t ∈ I, IsFlat (g t)) ∧ ∀ w, ∃ F : ℕ → ℝ, Tendsto F atTop (𝓝 0) ∧
      ∀ N, ∀ t ∈ I, ∀ x, |flatWord w (f N t) x - flatWord w (g t) x| ≤ F N := by
  choose F hF h using hc
  have hsub (w : List BootLetter) {N m : ℕ} (hN : N ≤ m) {t : T} (ht : t ∈ I) (x : FlatPoint) :
      |flatWord w (f m t) x - flatWord w (f N t) x| ≤ F w.length N := by
    have h₁ := h w.length N m hN t ht w le_rfl x
    rwa [flatWord_sub (hf m t) (hf N t)] at h₁
  have hex (w : List BootLetter) (t : T) (x : FlatPoint) :
      ∃ y, t ∈ I → Tendsto (fun N ↦ flatWord w (f N t) x) atTop (𝓝 y) := by
    by_cases ht : t ∈ I
    · have hcs : CauchySeq fun N ↦ flatWord w (f N t) x := by
        refine cauchySeq_of_le_tendsto_0 (fun N ↦ 2 * F w.length N) (fun n m N hn hm ↦ ?_) ?_
        · rw [Real.dist_eq]
          have k₁ := hsub w hn ht x
          have k₂ := hsub w hm ht x
          rw [abs_le] at k₁ k₂ ⊢
          constructor <;> linarith only [k₁.1, k₁.2, k₂.1, k₂.2]
        · simpa using (hF w.length).const_mul 2
      obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcs
      exact ⟨y, fun _ ↦ hy⟩
    · exact ⟨0, fun h ↦ absurd h ht⟩
  choose G hG using hex
  have hle (w : List BootLetter) (N : ℕ) {t : T} (ht : t ∈ I) (x : FlatPoint) :
      |flatWord w (f N t) x - G w t x| ≤ F w.length N := by
    rw [abs_sub_comm]
    refine le_of_tendsto (((hG w t x ht).sub_const _).abs) ?_
    filter_upwards [eventually_ge_atTop N] with m hm using hsub w hm ht x
  have hder {t : T} (ht : t ∈ I) (w : List BootLetter) (x : FlatPoint) :
      HasFDerivAt (G w t) (∑ l, G (l :: w) t x • flatCoordL l) x := by
    refine hasFDerivAt_of_tendstoUniformly (l := atTop) (f := fun N ↦ flatWord w (f N t))
      (f' := fun N x ↦ ∑ l, flatWord (l :: w) (f N t) x • flatCoordL l)
      (g' := fun x ↦ ∑ l, G (l :: w) t x • flatCoordL l) ?_
      (fun N x ↦ ?_) (fun x ↦ hG w t x ht) x
    · rw [Metric.tendstoUniformly_iff]
      intro ε hε
      have hlim : Tendsto (fun N ↦ ∑ l : BootLetter, F (w.length + 1) N * ‖flatCoordL l‖) atTop
          (𝓝 0) := by
        have : Tendsto (fun N ↦ ∑ l : BootLetter, F (w.length + 1) N * ‖flatCoordL l‖) atTop
            (𝓝 (∑ l : BootLetter, 0 * ‖flatCoordL l‖)) :=
          tendsto_finsetSum _ fun l _ ↦ (hF (w.length + 1)).mul_const _
        simpa using this
      filter_upwards [hlim.eventually_lt_const hε] with N hN x
      refine lt_of_le_of_lt ?_ hN
      rw [dist_eq_norm, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
      rw [← sub_smul, norm_smul, Real.norm_eq_abs, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (hle (l :: w) N ht x) (norm_nonneg _)
    · have h₁ := (((hf N t).word w).smooth.differentiable (by simp) x).hasFDerivAt
      rw [fderiv_flat_eq] at h₁
      exact h₁
  have hper {t : T} (ht : t ∈ I) (l : BootLetter) (x : FlatPoint) :
      G [] t (x + flatDir l) = G [] t x := by
    refine tendsto_nhds_unique (hG [] t (x + flatDir l) ht) ((hG [] t x ht).congr fun N ↦ ?_)
    exact ((hf N t).periodic l x).symm
  have hmain {t : T} (ht : t ∈ I) := isFlat_of_words (G := fun w ↦ G w t) (hder ht) (hper ht)
  refine ⟨G [], fun t ht ↦ (hmain ht).1, fun w ↦ ⟨F w.length, hF _, fun N t ht x ↦ ?_⟩⟩
  rw [(hmain ht).2 w]
  exact hle w N ht x

end NLW

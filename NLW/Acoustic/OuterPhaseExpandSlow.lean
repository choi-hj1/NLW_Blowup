module

public import NLW.Acoustic.OuterPhaseWords
public import NLW.Acoustic.OuterPhaseExpandTerm
import all NLW.Angular.InwardRadialTaper
import NLW.Angular.NormalExtension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Slow functions of the height and of the position on the sphere

Proof of Theorem 2 (Section 6.4). A function `φ(κ) G(κ, y)` which does not depend on the slow time
and whose derivatives in `κ` and in the rotations divided by `J` are small up to total order two
satisfies the description `OuterPhaseLeading` without waves. It applies to the slow coefficients of
the inward series with the radial taper.
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "Profile" => ℝ × ℝ × Space

variable {J ε η a b κ X : ℝ} {φ : ℝ → ℝ} {G : ℝ × Space → ℝ} {n : UnitSphere}

private theorem product_le {W : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hW : ContDiffOn ℝ ∞ W (Ici a))
    (hκ : a < κ) (hb : ∀ i ≤ 2, |iteratedDeriv i φ κ| ≤ b) {l : ℕ} (hl : l ≤ 2)
    (hX : ∀ i ≤ l, |iteratedDerivWithin i W (Ici a) κ| ≤ X) :
    |iteratedDerivWithin l (fun s ↦ φ s * W s) (Ici a) κ| ≤ 4 * (b * X) := by
  have hb₀ : 0 ≤ b := (abs_nonneg _).trans (hb 0 (Nat.zero_le _))
  have hX₀ : 0 ≤ X := (abs_nonneg _).trans (hX 0 (Nat.zero_le _))
  have hφ' (i : ℕ) (hi : i ≤ 2) : ‖iteratedFDerivWithin ℝ i φ (Ici a) κ‖ ≤ b := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Ici a) (hφ.contDiffAt.of_le (by simp))
      hκ.le, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hb i hi
  have h := norm_iteratedFDerivWithin_mul_le (hφ.contDiffOn (s := Ici a)) hW (uniqueDiffOn_Ici a)
    hκ.le (n := l) (by simp)
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin] at h
  refine h.trans ?_
  calc _ ≤ ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * (b * X) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi' : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        refine mul_le_mul (hφ' i (hi'.trans hl)) ?_ (norm_nonneg _) hb₀
        rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
        exact hX _ (Nat.sub_le l i)
    _ = (2 ^ l : ℝ) * (b * X) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
        norm_num
    _ ≤ (2 ^ 2 : ℝ) * (b * X) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hb₀ hX₀)
        exact pow_le_pow_right₀ (by norm_num) hl
    _ = _ := by norm_num

/-- The derivatives in the height at an interior point, read from the slices. -/
private theorem slice_deriv {F : ℝ × Space → ℝ} (hF : ContDiffOn ℝ ∞ F (Ici a ×ˢ univ))
    (hκ : a < κ) (y : Space) :
    fderiv ℝ F (κ, y) (1, 0) = iteratedDerivWithin 1 (fun s ↦ F (s, y)) (Ici a) κ ∧
      fderiv ℝ (fderiv ℝ F) (κ, y) (1, 0) (1, 0) =
        iteratedDerivWithin 2 (fun s ↦ F (s, y)) (Ici a) κ := by
  have hat (s : ℝ) (hs : a < s) : ContDiffAt ℝ ∞ F (s, y) :=
    hF.contDiffAt (prod_mem_nhds (Ici_mem_nhds hs) univ_mem)
  have hline (s : ℝ) : HasDerivAt (fun s : ℝ ↦ (s, y)) (1, 0) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s y)
  have hd (s : ℝ) (hs : a < s) : HasDerivAt (fun s ↦ F (s, y)) (fderiv ℝ F (s, y) (1, 0)) s :=
    ((hat s hs).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (hline s)
  have h₁ (s : ℝ) (hs : a < s) : iteratedDerivWithin 1 (fun s ↦ F (s, y)) (Ici a) s =
      fderiv ℝ F (s, y) (1, 0) := by
    rw [iteratedDerivWithin_one]
    exact (hd s hs).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici a s hs.le)
  refine ⟨(h₁ κ hκ).symm, ?_⟩
  have h₂ : HasFDerivAt (fun x ↦ fderiv ℝ F x ((1, 0) : ℝ × Space))
      ((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × Space)).comp (fderiv ℝ (fderiv ℝ F) (κ, y)))
        (κ, y) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × Space)).hasFDerivAt.comp _
      (((hat κ hκ).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h₃ : HasDerivAt (fun s ↦ fderiv ℝ F (s, y) (1, 0))
      (((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × Space)).comp (fderiv ℝ (fderiv ℝ F) (κ, y)))
        ((1, 0) : ℝ × Space)) κ :=
    HasFDerivAt.comp_hasDerivAt (l := fun x ↦ fderiv ℝ F x ((1, 0) : ℝ × Space)) κ h₂ (hline κ)
  have h₄ : iteratedDerivWithin 1 (fun s ↦ F (s, y)) (Ici a) =ᶠ[𝓝 κ]
      fun s ↦ fderiv ℝ F (s, y) (1, 0) := by
    filter_upwards [Ioi_mem_nhds hκ] with s hs
    exact h₁ s hs
  rw [iteratedDerivWithin_succ]
  exact ((h₃.congr_of_eventuallyEq h₄).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Ici a κ hκ.le)).symm

/-- The description without waves of `φ(κ) G(κ, y)` at an interior point `κ > a`. The first two derivatives of
`φ` are at most `b`, the rotations divided by `J` and the derivatives in `κ` of `G` of total order at most two are
at most `X` at the point, and `36 b X ≤ ε η` with `0 < ε ≤ 1`. -/
theorem outerPhaseLeading_slow {ι : Type*} (w : ι → OuterPhaseWave) (hφ : ContDiff ℝ ∞ φ)
    (hG : ContDiffOn ℝ ∞ G (Ici a ×ˢ univ)) (hκ : a < κ) (hb : ∀ i ≤ 2, |iteratedDeriv i φ κ| ≤ b)
    (hX : ∀ (l : ℕ) (v : List (Fin 3 × Fin 3)), l + v.length ≤ 2 →
      |iteratedDerivWithin l (fun s ↦ scaledSphereWord J v (fun x ↦ G (s, (x : Space))) n)
        (Ici a) κ| ≤ X) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hη : 36 * (b * X) ≤ ε * η) :
    OuterPhaseLeading J ε η 0 0 ∅ w (fun q ↦ φ q.2.1 * G q.2) κ n := by
  have hb₀ : 0 ≤ b := (abs_nonneg _).trans (hb 0 (Nat.zero_le _))
  have hX₀ : 0 ≤ X := (abs_nonneg _).trans (hX 0 [] (Nat.zero_le _))
  have hbX : 0 ≤ b * X := mul_nonneg hb₀ hX₀
  have hη₀ : 0 ≤ ε * η := (by positivity : 0 ≤ 36 * (b * X)).trans hη
  have hη₁ : ε * η ≤ η := mul_le_of_le_one_left (nonneg_of_mul_nonneg_right hη₀ hε) hε₁
  -- The product as a function on the slab, its slices and its words.
  let F : ℝ × Space → ℝ := fun z ↦ φ z.1 * G z
  have hF : ContDiffOn ℝ ∞ F (Ici a ×ˢ univ) := (hφ.comp contDiff_fst).contDiffOn.mul hG
  have hword (v : List (Fin 3 × Fin 3)) (s : ℝ) : scaledSphereWord J v (fun x ↦ F (s, (x : Space))) n =
      φ s * scaledSphereWord J v (fun x ↦ G (s, (x : Space))) n :=
    congrFun (scaledSphereWord_const_mul J v (φ s) fun x ↦ G (s, (x : Space))) n
  have hall (l : ℕ) (v : List (Fin 3 × Fin 3)) (hl : l + v.length ≤ 2) :
      |scaledSphereWord J v (fun y ↦ iteratedDerivWithin l (fun s ↦ F (s, (y : Space))) (Ici a) κ) n| ≤
        4 * (b * X) := by
    have h₁ := scaledSphereWord_iteratedDerivWithin_comm (J := J) hF
      (u := fun s x ↦ F (s, (x : Space))) (fun _ _ _ ↦ rfl) l v hκ.le n
    rw [h₁]
    have h₂ : (fun s ↦ scaledSphereWord J v (fun x ↦ F (s, (x : Space))) n) =
        fun s ↦ φ s * scaledSphereWord J v (fun x ↦ G (s, (x : Space))) n := funext (hword v)
    rw [h₂]
    exact product_le hφ (contDiffOn_inward_scaledSphereWord hG v n) hκ hb (by omega)
      fun i hi ↦ hX i v (by omega)
  -- The profile does not depend on `a`.
  let π : Profile →L[ℝ] ℝ × Space := ContinuousLinearMap.snd ℝ ℝ (ℝ × Space)
  have hlift (y : Space) : ContDiffAt ℝ 2 (fun q : Profile ↦ φ q.2.1 * G q.2) (0, κ, y) ∧
      (∀ v : Profile, fderiv ℝ (fun q : Profile ↦ φ q.2.1 * G q.2) (0, κ, y) v = fderiv ℝ F (κ, y) v.2) ∧
        ∀ v v' : Profile, fderiv ℝ (fderiv ℝ fun q : Profile ↦ φ q.2.1 * G q.2) (0, κ, y) v v' =
          fderiv ℝ (fderiv ℝ F) (κ, y) v.2 v'.2 := by
    have h₀ : π (0, κ, y) + 0 = (κ, y) := add_zero _
    have h₁ : ContDiffAt ℝ 2 F (κ, y) :=
      (hF.contDiffAt (prod_mem_nhds (Ici_mem_nhds hκ) univ_mem)).of_le (by simp)
    have h := outerPhaseExpand_fderiv_affine (F := F) π 0 (x := (0, κ, y)) (by rw [h₀]; exact h₁)
    rw [h₀] at h
    have h₂ : (fun q ↦ F (π q + 0)) = fun q : Profile ↦ φ q.2.1 * G q.2 :=
      funext fun q ↦ congrArg F (add_zero q.2)
    rwa [h₂] at h
  obtain ⟨hreg, hd₁, hd₂⟩ := hlift (n : Space)
  have hsl (y : Space) := slice_deriv hF hκ y
  have h36 : 4 * (b * X) ≤ ε * η / 9 := by linarith only [hη]
  refine outerPhaseLeading_of_words hreg ?_ ?_ (fun i ↦ ?_) ?_ ?_ ?_ (fun i ↦ ?_) (fun i ↦ ?_)
    (fun i j ↦ ?_)
  · rw [hd₁, sub_zero]
    change |fderiv ℝ F (κ, (n : Space)) (1, 0)| ≤ η
    rw [(hsl n).1]
    exact (hall 1 [] (by simp)).trans (by linarith only [h36, hη₁, hη₀])
  · rw [hd₁]
    change |fderiv ℝ F (κ, (n : Space)) 0| ≤ ε * η
    rwa [map_zero, abs_zero]
  · have h₁ := hall 0 [(i, i + 1)] (by simp)
    simp only [iteratedDerivWithin_zero] at h₁
    exact h₁.trans (by linarith only [h36, hη₀])
  · rw [outerPhaseSecond, hd₂]
    change |fderiv ℝ (fderiv ℝ F) (κ, (n : Space)) 0 0| ≤ η
    rw [map_zero, abs_zero]
    exact hη₀.trans hη₁
  · rw [outerPhaseSecond, hd₂]
    change |fderiv ℝ (fderiv ℝ F) (κ, (n : Space)) 0 (1, 0)| ≤ η
    rw [map_zero, zero_apply, abs_zero]
    exact hη₀.trans hη₁
  · rw [outerPhaseSecond, hd₂, sub_zero]
    change |fderiv ℝ (fderiv ℝ F) (κ, (n : Space)) (1, 0) (1, 0)| ≤ η
    rw [(hsl n).2]
    exact (hall 2 [] (by simp)).trans (by linarith only [h36, hη₁, hη₀])
  · have h₁ : (fun z : UnitSphere ↦ fderiv ℝ (fun q : Profile ↦ φ q.2.1 * G q.2)
        (0, κ, (z : Space)) (1, 0, 0)) = fun _ ↦ (0 : ℝ) * 0 := by
      funext z
      rw [(hlift z).2.1]
      change fderiv ℝ F (κ, (z : Space)) 0 = 0 * 0
      rw [map_zero, mul_zero]
    rw [h₁, scaledSphereWord_const_mul]
    beta_reduce
    rw [zero_mul, abs_zero]
    linarith only [hη₀, hη₁]
  · have h₁ : (fun z : UnitSphere ↦ fderiv ℝ (fun q : Profile ↦ φ q.2.1 * G q.2)
        (0, κ, (z : Space)) (0, 1, 0)) =
          fun z : UnitSphere ↦ iteratedDerivWithin 1 (fun s ↦ F (s, (z : Space))) (Ici a) κ := by
      funext z
      rw [(hlift z).2.1]
      exact (hsl z).1
    rw [h₁]
    exact (hall 1 [(i, i + 1)] (by simp)).trans (by linarith only [h36, hη₁, hη₀])
  · have h₁ := hall 0 [(j, j + 1), (i, i + 1)] (by simp)
    simp only [iteratedDerivWithin_zero] at h₁
    exact h₁.trans (by linarith only [h36, hη₁])

end NLW

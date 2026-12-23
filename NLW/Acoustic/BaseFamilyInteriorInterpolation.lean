module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Interpolation of derivatives for a damping family

Corollary 6.4, the limit `δ → 0`. At fixed `ε` a family whose derivatives through order `n + 1` are
bounded on a neighborhood of `S`, uniformly in the damping, and which tends to zero uniformly on
that neighborhood, has derivatives through order `n` tending to zero uniformly on `S`. This passes
from uniform closeness of the outer graphs to closeness in `C⁴⁸`.
-/

public section

open Metric Set
open scoped ContDiff

namespace NLW

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- One interpolation step: a function of size `η` on a ball of radius larger
than `h`, whose derivative is Lipschitz with constant `M` from the center, has
derivative at most `2 η / h + M h` at the center. -/
theorem norm_fderiv_le_of_small_of_lipschitz {f : E → F} {f' : E → E →L[ℝ] F} {z : E}
    {η M h : ℝ} (hh : 0 < h) (hη : 0 ≤ η) (hM : 0 ≤ M)
    (hf : ∀ w ∈ closedBall z h, HasFDerivAt f (f' w) w)
    (hsmall : ∀ w ∈ closedBall z h, ‖f w‖ ≤ η)
    (hlip : ∀ w ∈ closedBall z h, ‖f' w - f' z‖ ≤ M * h) :
    ‖f' z‖ ≤ 2 * η / h + M * h := by
  have hz : z ∈ closedBall z h := mem_closedBall_self hh.le
  refine (f' z).opNorm_le_of_unit_norm (by positivity) fun v hv ↦ ?_
  have hw : z + h • v ∈ closedBall z h := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hv, mul_one,
      Real.norm_of_nonneg hh.le]
  have hmean := (convex_closedBall z h).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun w hw ↦ (hf w hw).hasFDerivWithinAt) hlip hz hw
  rw [add_sub_cancel_left, norm_smul, hv, mul_one, Real.norm_of_nonneg hh.le, map_smul] at hmean
  have hle : h * ‖f' z v‖ ≤ 2 * η + M * h * h := by
    have h₁ : h • f' z v = f (z + h • v) - f z - (f (z + h • v) - f z - h • f' z v) := by abel
    calc
      h * ‖f' z v‖ = ‖h • f' z v‖ := by rw [norm_smul, Real.norm_of_nonneg hh.le]
      _ ≤ ‖f (z + h • v)‖ + ‖f z‖ + ‖f (z + h • v) - f z - h • f' z v‖ := by
        rw [h₁]
        refine (norm_sub_le _ _).trans ?_
        rw [← h₁]
        exact add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ η + η + M * h * h := add_le_add (add_le_add (hsmall _ hw) (hsmall _ hz)) hmean
      _ = 2 * η + M * h * h := by ring
  rw [show 2 * η / h + M * h = (2 * η + M * h * h) / h by field_simp, le_div_iff₀ hh, mul_comm]
  exact hle

/-- Corollary 6.4, the limit `δ → 0`, passage to higher norms: uniform bounds through order `n + 1`
near `S` and uniform convergence near `S` give uniform convergence on `S` of all derivatives through
order `n`. -/
theorem exists_iteratedFDeriv_le_of_bounded_of_small {g : ℝ → E → F} {S : Set E} {n : ℕ}
    {ρ cap M : ℝ} (hρ : 0 < ρ) (hcap : 0 < cap)
    (hreg : ∀ δ ∈ Ioc 0 cap, ∀ z ∈ thickening ρ S, ContDiffAt ℝ ((n + 1 : ℕ) : ℕ∞ω) (g δ) z)
    (hbound : ∀ δ ∈ Ioc 0 cap, ∀ j ≤ n + 1, ∀ z ∈ thickening ρ S,
      ‖iteratedFDeriv ℝ j (g δ) z‖ ≤ M)
    (hlim : ∀ τ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∀ z ∈ thickening ρ S,
      ‖g δ z‖ ≤ τ) :
    ∀ τ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∀ j ≤ n, ∀ z ∈ S,
      ‖iteratedFDeriv ℝ j (g δ) z‖ ≤ τ := by
  let M₀ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right _ _
  have hstep : ∀ j ≤ n, ∀ r < ρ, ∀ τ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀,
      ∀ z ∈ thickening r S, ‖iteratedFDeriv ℝ j (g δ) z‖ ≤ τ := by
    intro j
    induction j with
    | zero =>
      intro _ r hr τ hτ
      obtain ⟨δ₀, hδ₀, h⟩ := hlim τ hτ
      refine ⟨δ₀, hδ₀, fun δ hδ z hz ↦ ?_⟩
      rw [norm_iteratedFDeriv_zero]
      exact h δ hδ z (thickening_mono hr.le S hz)
    | succ j ih =>
      intro hj r hr τ hτ
      let h := min ((ρ - r) / 2) (τ / (2 * (M₀ + 1)))
      have hh : 0 < h := lt_min (half_pos (sub_pos.mpr hr)) (by positivity)
      have hhρ : h ≤ (ρ - r) / 2 := min_le_left _ _
      have hMh : M₀ * h ≤ τ / 2 := by
        have h₁ : (M₀ + 1) * h ≤ (M₀ + 1) * (τ / (2 * (M₀ + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        have h₂ : (M₀ + 1) * (τ / (2 * (M₀ + 1))) = τ / 2 := by field_simp
        rw [h₂] at h₁
        exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hh.le).trans h₁
      obtain ⟨δ₀, hδ₀, hsmall⟩ := ih (Nat.le_of_succ_le hj) ((r + ρ) / 2)
        (by linarith only [hr]) (τ * h / 4) (by positivity)
      refine ⟨min δ₀ cap, lt_min hδ₀ hcap, fun δ hδ z hz ↦ ?_⟩
      have hδa : δ ∈ Ioc 0 δ₀ := ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩
      have hδb : δ ∈ Ioc 0 cap := ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩
      have hball : closedBall z h ⊆ thickening ((r + ρ) / 2) S := by
        intro w hw
        obtain ⟨x, hx, hzx⟩ := mem_thickening_iff.mp hz
        refine mem_thickening_iff.mpr ⟨x, hx, ?_⟩
        have hwz : dist w z ≤ h := hw
        linarith only [dist_triangle w z x, hwz, hzx, hhρ]
      have hball' : closedBall z h ⊆ thickening ρ S :=
        hball.trans (thickening_mono (by linarith only [hr]) S)
      have hdiff (i : ℕ) (hi : i < n + 1) (w : E) (hw : w ∈ closedBall z h) :
          DifferentiableAt ℝ (iteratedFDeriv ℝ i (g δ)) w :=
        (hreg δ hδb w (hball' hw)).differentiableAt_iteratedFDeriv (by exact_mod_cast hi)
      have hD (w : E) (hw : w ∈ closedBall z h) :
          HasFDerivAt (iteratedFDeriv ℝ j (g δ)) (fderiv ℝ (iteratedFDeriv ℝ j (g δ)) w) w :=
        (hdiff j (by omega) w hw).hasFDerivAt
      have hsucc : fderiv ℝ (iteratedFDeriv ℝ j (g δ)) =
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F) ∘
            iteratedFDeriv ℝ (j + 1) (g δ) := fderiv_iteratedFDeriv
      have hlip : ∀ w ∈ closedBall z h, ‖fderiv ℝ (iteratedFDeriv ℝ j (g δ)) w -
          fderiv ℝ (iteratedFDeriv ℝ j (g δ)) z‖ ≤ M₀ * h := by
        intro w hw
        have hiso : ‖fderiv ℝ (iteratedFDeriv ℝ j (g δ)) w -
            fderiv ℝ (iteratedFDeriv ℝ j (g δ)) z‖ =
              ‖iteratedFDeriv ℝ (j + 1) (g δ) w - iteratedFDeriv ℝ (j + 1) (g δ) z‖ := by
          rw [hsucc]
          exact ((dist_eq_norm _ _).symm.trans
            ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) F).dist_map _ _)).trans
              (dist_eq_norm _ _)
        rw [hiso]
        have hmean := (convex_closedBall z h).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
          (f := iteratedFDeriv ℝ (j + 1) (g δ)) (C := M₀)
          (fun x hx ↦ hdiff (j + 1) (by omega) x hx)
          (fun x hx ↦ by
            rw [norm_fderiv_iteratedFDeriv]
            exact (hbound δ hδb (j + 1 + 1) (by omega) x (hball' hx)).trans (le_max_left _ _))
          (mem_closedBall_self hh.le) hw
        refine hmean.trans (mul_le_mul_of_nonneg_left ?_ hM₀)
        rw [← dist_eq_norm]
        exact hw
      have hmain := norm_fderiv_le_of_small_of_lipschitz hh (by positivity) hM₀ hD
        (fun w hw ↦ hsmall δ hδa w (hball hw)) hlip
      rw [norm_fderiv_iteratedFDeriv] at hmain
      refine hmain.trans ?_
      have he : 2 * (τ * h / 4) / h = τ / 2 := by field_simp; ring
      rw [he]
      linarith only [hMh]
  intro τ hτ
  have hfam (j : Fin (n + 1)) := hstep j (Nat.lt_succ_iff.mp j.isLt) (ρ / 2)
    (half_lt_self hρ) τ hτ
  choose d hd hdle using hfam
  obtain ⟨j₀, -, hmin⟩ := Finset.exists_min_image Finset.univ d ⟨0, Finset.mem_univ _⟩
  refine ⟨d j₀, hd j₀, fun δ hδ j hj z hz ↦ ?_⟩
  exact hdle ⟨j, Nat.lt_succ_iff.mpr hj⟩ δ ⟨hδ.1, hδ.2.trans (hmin _ (Finset.mem_univ _))⟩ z
    (self_subset_thickening (half_pos hρ) S hz)

end NLW

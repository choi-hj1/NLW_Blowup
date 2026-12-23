module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Perturbations of Galerkin mass solves -/

public section

namespace NLW

open Filter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A projected mass solve is stable under perturbations of the right-hand side
and of the mass applied to the exact solution. The remaining error is controlled
by the orthogonal projection tail. -/
theorem norm_graphGalerkin_mass_sub_le_of_perturbation
    (S : Submodule ℝ H) [S.HasOrthogonalProjection] (Mₙ M : H →L[ℝ] H)
    {c : ℝ} (hc : 0 < c)
    (hMₙ : ∀ w : S, c * ‖(w : H)‖ ^ 2 ≤ inner ℝ (w : H) (Mₙ w))
    {x Fₙ F : H} {v : S}
    (hv : S.orthogonalProjectionOnto (Mₙ v) = S.orthogonalProjectionOnto Fₙ)
    (hx : M x = F) :
    ‖(v : H) - x‖ ≤ c⁻¹ * (‖Fₙ - F‖ + ‖(Mₙ - M) x‖) +
      (1 + c⁻¹ * ‖Mₙ‖) * ‖x - (S.orthogonalProjectionOnto x : H)‖ := by
  let p := S.orthogonalProjectionOnto x
  let w : S := v - p
  let r := (Fₙ - F) - (Mₙ - M) x + Mₙ (x - (p : H))
  have hr : Fₙ - Mₙ p = r := by
    dsimp only [r]
    rw [sub_apply, map_sub, hx]
    abel
  have hw : S.orthogonalProjectionOnto (Mₙ w) = S.orthogonalProjectionOnto r := by
    change S.orthogonalProjectionOnto (Mₙ ((v : H) - (p : H))) = _
    rw [map_sub, map_sub, hv, ← map_sub, hr]
  have hcoercive : c * ‖w‖ ≤ ‖r‖ := by
    by_cases hw0 : w = 0
    · simpa only [hw0, norm_zero, mul_zero] using norm_nonneg r
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hw0)
    calc
      ‖w‖ * (c * ‖w‖) = c * ‖(w : H)‖ ^ 2 := by
        change _ = c * ‖w‖ ^ 2
        ring
      _ ≤ inner ℝ (w : H) (Mₙ w) := hMₙ w
      _ = inner ℝ w (S.orthogonalProjectionOnto r) := by
        rw [← S.inner_orthogonalProjectionOnto_eq_of_mem_left w (Mₙ w), hw]
      _ ≤ ‖w‖ * ‖S.orthogonalProjectionOnto r‖ := real_inner_le_norm _ _
      _ ≤ ‖w‖ * ‖r‖ :=
        mul_le_mul_of_nonneg_left (S.norm_orthogonalProjectionOnto_apply_le r) (norm_nonneg w)
  have hres : ‖r‖ ≤ ‖Fₙ - F‖ + ‖(Mₙ - M) x‖ + ‖Mₙ‖ * ‖x - (p : H)‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (Mₙ.le_opNorm _))
  have herror : ‖w‖ ≤ c⁻¹ * ‖r‖ := by
    rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
    exact hcoercive
  calc
    ‖(v : H) - x‖ = ‖((v : H) - (p : H)) + ((p : H) - x)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖w‖ + ‖x - (p : H)‖ := by
      rw [norm_sub_rev x (p : H)]
      exact norm_add_le _ _
    _ ≤ c⁻¹ * (‖Fₙ - F‖ + ‖(Mₙ - M) x‖ + ‖Mₙ‖ * ‖x - (p : H)‖) +
        ‖x - (p : H)‖ :=
      add_le_add_left (herror.trans (mul_le_mul_of_nonneg_left hres (inv_nonneg.mpr hc.le))) _
    _ = _ := by
      change _ = c⁻¹ * (‖Fₙ - F‖ + ‖(Mₙ - M) x‖) +
        (1 + c⁻¹ * ‖Mₙ‖) * ‖x - (p : H)‖
      ring

/-- Uniform convergence of the right-hand side, the mass residual on the exact
normal, and the projection tail implies uniform convergence of the projected
normals on the time set, in particular on a time interval. -/
theorem tendstoUniformlyOn_graphGalerkin_normal
    {ι : Type*} {l : Filter ι} {I : Set ℝ}
    (S : ι → Submodule ℝ H) [∀ n, (S n).HasOrthogonalProjection]
    (Mₙ : ι → ℝ → H →L[ℝ] H) (M : ℝ → H →L[ℝ] H)
    (v : (n : ι) → ℝ → S n) (x : ℝ → H) (Fₙ : ι → ℝ → H) (F : ℝ → H)
    {c K : ℝ} (hc : 0 < c) (hK : 0 ≤ K)
    (hMₙ : ∀ n t, t ∈ I → ∀ w : S n, c * ‖(w : H)‖ ^ 2 ≤ inner ℝ (w : H) (Mₙ n t w))
    (hbound : ∀ᶠ n in l, ∀ t ∈ I, ‖Mₙ n t‖ ≤ K)
    (hv : ∀ n t, t ∈ I → (S n).orthogonalProjectionOnto (Mₙ n t (v n t)) =
      (S n).orthogonalProjectionOnto (Fₙ n t))
    (hx : ∀ t ∈ I, M t (x t) = F t)
    (hF : TendstoUniformlyOn Fₙ F l I)
    (hM : TendstoUniformlyOn (fun n t => (Mₙ n t - M t) (x t)) (fun _ => 0) l I)
    (htail : TendstoUniformlyOn (fun n t => x t - ((S n).orthogonalProjectionOnto (x t) : H))
      (fun _ => 0) l I) :
    TendstoUniformlyOn (fun n t => (v n t : H)) x l I := by
  rw [Metric.tendstoUniformlyOn_iff] at hF hM htail ⊢
  intro ε hε
  have hi : 0 < c⁻¹ := inv_pos.mpr hc
  have hweight : 0 < 1 + c⁻¹ * K :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hi.le hK)
  let D := 2 * c⁻¹ + (1 + c⁻¹ * K)
  have hD : 0 < D := add_pos (mul_pos two_pos hi) hweight
  let δ := ε / D
  have hδ : 0 < δ := div_pos hε hD
  filter_upwards [hbound, hF δ hδ, hM δ hδ, htail δ hδ] with n hn hFn hMn hpn t ht
  rw [dist_comm, dist_eq_norm]
  have hFδ : ‖Fₙ n t - F t‖ < δ := by
    simpa only [dist_comm (F t), dist_eq_norm] using hFn t ht
  have hMδ : ‖(Mₙ n t - M t) (x t)‖ < δ := by
    simpa only [dist_eq_norm, zero_sub, norm_neg] using hMn t ht
  have hpδ : ‖x t - ((S n).orthogonalProjectionOnto (x t) : H)‖ < δ := by
    simpa only [dist_eq_norm, zero_sub, norm_neg] using hpn t ht
  have hcoef : 1 + c⁻¹ * ‖Mₙ n t‖ ≤ 1 + c⁻¹ * K :=
    add_le_add_right (mul_le_mul_of_nonneg_left (hn t ht) hi.le) 1
  calc
    _ ≤ c⁻¹ * (‖Fₙ n t - F t‖ + ‖(Mₙ n t - M t) (x t)‖) +
        (1 + c⁻¹ * ‖Mₙ n t‖) * ‖x t - ((S n).orthogonalProjectionOnto (x t) : H)‖ :=
      norm_graphGalerkin_mass_sub_le_of_perturbation
        (S n) (Mₙ n t) (M t) hc (hMₙ n t ht) (hv n t ht) (hx t ht)
    _ < c⁻¹ * (δ + δ) + (1 + c⁻¹ * K) * δ :=
      add_lt_add (mul_lt_mul_of_pos_left (add_lt_add hFδ hMδ) hi)
        ((mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)).trans_lt
          (mul_lt_mul_of_pos_left hpδ hweight))
    _ = D * δ := by
      dsimp only [D]
      ring
    _ = ε := by
      dsimp only [δ]
      rw [mul_comm, div_mul_cancel₀ _ hD.ne']

end NLW

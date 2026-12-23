module

public import NLW.Acoustic.OuterExactPieces
public import NLW.Angular.InwardRealization
import NLW.Acoustic.OuterExactPartition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The slow set stays away from the packets

Section 4.5. The slow set is the support of the cutoff of the region between the disks of the chart
solutions. If each packet center lies in one of the disks, at distance at least `d / 10 + 3` from
the circle of radius `(7 / 5) R` about the disk center, then the directions of the slow set have
distance at least `d / 10 + 3` from all packet centers. All distances are measured on the sphere of
radius `Q = ε J`. The condition holds for the disks about the packet centers, with `R < d / 4`, the
radius in the definition of the set `𝒪` in the paper, and also for the larger disks about the
centers of the packet charts.
-/

public section

open Set
open scoped Topology

namespace NLW

/-- Section 4.5, the geometry of the slow set. The disks of scale `R` about the points `cen k` are
separated, and every point `q` of the set `S` of packet centers satisfies `Q |q - cen k| + ρ ≤ (7 /
5) R` for some disk. Then the points of the slow set have distance at least `ρ / Q` from `S`.
-/
theorem outerExactQuiet_le_dist {κ : Type} [Fintype κ] {Q R ρ : ℝ} {cen : κ → UnitSphere} (hR : 0 < R)
    (hQ : 0 < Q) (hsep : Pairwise fun k l ↦ 4 * R < Q * ‖(cen k : Space) - cen l‖) {S : Set UnitSphere}
    (hS : ∀ q ∈ S, ∃ k, Q * dist q (cen k) + ρ ≤ 7 / 5 * R) {y : UnitSphere}
    (hy : y ∈ outerExactSlowSet Q R cen) {q : UnitSphere} (hq : q ∈ S) : ρ / Q ≤ dist y q := by
  obtain ⟨k, hk⟩ := hS q hq
  have h₁ := outerExactPartition_none_support hR hy hsep hQ.le k
  have h₂ : 7 / 5 * R ≤ Q * dist y (cen k) := by
    refine le_of_sq_le_sq ?_ (mul_nonneg hQ.le dist_nonneg)
    change (7 / 5 * R) ^ 2 ≤ (Q * dist (y : Space) (cen k : Space)) ^ 2
    rw [dist_eq_norm]
    refine le_trans ?_ h₁
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg R)
  have h₃ := mul_le_mul_of_nonneg_left (dist_triangle y q (cen k)) hQ.le
  rw [mul_add] at h₃
  rw [div_le_iff₀ hQ, mul_comm (dist y q)]
  linarith only [hk, h₂, h₃]

/-- The disks of scale `R` about the points `cen k` on the sphere of radius `J` contain the packets of `P`:
they are separated, and each packet center has distance at least `d / 10 + 3` from the circle of radius
`(7 / 5) R` of one of them. -/
structure InwardPacketData.OuterExactQuietDisks {N Λ : ℕ} {aStar J D d : ℝ}
    (P : InwardPacketData N Λ aStar J D d) {κ : Type} (R : ℝ) (cen : κ → UnitSphere) : Prop where
  pos : 0 < R
  separated : Pairwise fun k l ↦ 4 * R < J * ‖(cen k : Space) - cen l‖
  packets : ∀ i q, q ∈ P.packets i → ∃ k, J * dist q (cen k) + (d / 10 + 3) ≤ 7 / 5 * R

namespace InwardPacketData

variable {N Λ : ℕ} {aStar J D d R : ℝ} (P : InwardPacketData N Λ aStar J D d)

/-- The points of the slow set have distance at least `d / 10 + 3` from all packets. -/
theorem OuterExactQuietDisks.far {P : InwardPacketData N Λ aStar J D d} {κ : Type} [Fintype κ]
    {cen : κ → UnitSphere} (h : P.OuterExactQuietDisks R cen) {y : UnitSphere}
    (hy : y ∈ outerExactSlowSet J R cen) (i : Fin P.count) (q : UnitSphere) (hq : q ∈ P.packets i) :
    (d / 10 + 3) / J ≤ dist y q :=
  outerExactQuiet_le_dist h.pos (zero_lt_one.trans_le P.radius_ge_one) h.separated
    (S := {q | ∃ i, q ∈ P.packets i}) (fun q ⟨i, hq⟩ ↦ h.packets i q hq) hy ⟨i, hq⟩

/-- The disks about all packet centers, as in Section 4.5, with `d / 14 + 15 / 7 ≤ R < d / 4`.
-/
theorem outerExactQuietDisks_packets (hR : d / 10 + 3 ≤ 7 / 5 * R) (hRd : 4 * R < d) :
    P.OuterExactQuietDisks (κ := Σ i, {q // q ∈ P.packets i}) R fun k ↦ k.2.1 := by
  have hJ := zero_lt_one.trans_le P.radius_ge_one
  refine ⟨by linarith only [hR, hRd], fun k l hkl ↦ ?_, fun i q hq ↦ ⟨⟨i, q, hq⟩, ?_⟩⟩
  · have h₁ : d / J ≤ dist k.2.1 l.2.1 := by
      by_cases h : k.1 = l.1
      · obtain ⟨i, q, hq⟩ := k
        obtain ⟨j, q', hq'⟩ := l
        obtain rfl : i = j := h
        refine P.geometry.inner_separated i hq hq' fun hqq ↦ hkl ?_
        change q = q' at hqq
        subst hqq
        rfl
      · exact P.geometry.packets_separated h _ k.2.2 _ l.2.2
    have h₂ := mul_le_mul_of_nonneg_left h₁ hJ.le
    rw [mul_div_cancel₀ _ hJ.ne'] at h₂
    change 4 * R < J * ‖(k.2.1 : Space) - (l.2.1 : Space)‖
    rw [← dist_eq_norm]
    exact hRd.trans_le h₂
  · rw [dist_self, mul_zero, zero_add]
    exact hR

/-- The disks about the centers of the packet charts, with `D + d / 10 + 3 ≤ (7 / 5) R` and `R ≤ 4 D`. For
`d ≤ D` and `D ≥ 20` it is enough that `(5 / 4) D ≤ R ≤ 4 D`. -/
theorem outerExactQuietDisks_centers (hR : D + d / 10 + 3 ≤ 7 / 5 * R) (hRD : R ≤ 4 * D) (hR₀ : 0 < R) :
    P.OuterExactQuietDisks R P.centers := by
  have hJ := zero_lt_one.trans_le P.radius_ge_one
  have hD : 0 < D := by linarith only [(div_pos_iff_of_pos_right hJ).mp P.taper_pos]
  refine ⟨hR₀, fun k l hkl ↦ ?_, fun i q hq ↦ ⟨i, ?_⟩⟩
  · have h₁ : 20 * (D / J) ≤ dist (P.centers k : Space) (P.centers l : Space) :=
      P.geometry.outer_separated hkl
    have h₂ := mul_le_mul_of_nonneg_left h₁ hJ.le
    have h₃ : J * (20 * (D / J)) = 20 * D := by
      rw [mul_left_comm, mul_div_cancel₀ _ hJ.ne']
    rw [dist_eq_norm, h₃] at h₂
    linarith only [h₂, hRD, hD]
  · have h₁ : dist q (P.centers i) < D / J := P.geometry.inner_subset i hq
    have h₂ := (mul_lt_mul_of_pos_left h₁ hJ).le
    rw [mul_div_cancel₀ _ hJ.ne'] at h₂
    linarith only [h₂, hR]

end InwardPacketData

end NLW

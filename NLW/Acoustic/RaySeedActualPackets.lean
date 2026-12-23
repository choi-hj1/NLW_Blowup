module

public import NLW.Acoustic.OuterSlowPackets
public import NLW.Scalar.PacketLargeMomentum

import NLW.Angular.ChordAngle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The packet centers for the ray geometry

Section 3.3, the packets on the sphere. The packet centers of the packet data `InwardPacketData`, as
points of the sphere of radius `J`, have pairwise round distance at least `d`. The set `𝒪` of the
ray geometry, the points at round distance at least `d / 4` from all centers, is the set
`outerSlowCenters` of the outgoing slow solution.

* `raySeedCenter`: the centers.
* `raySeedCenter_separated`: their separation.
* `raySeedCenter_far_iff`: the set `𝒪`.
-/

public section

noncomputable section

open Metric Set
open scoped InnerProductSpace

namespace NLW

variable {N Λ : ℕ} {aStar J D d : ℝ}

/-- The point of the sphere of radius `J` in the direction `q`. -/
theorem raySeed_smul_mem (hJ : 0 ≤ J) (q : UnitSphere) :
    J • (q : Space) ∈ sphere (0 : Space) J := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hJ, mem_sphere_zero_iff_norm.mp q.2,
    mul_one]

/-- The packet centers of the packet data, on the sphere of radius `J`. The index is a chart with
one of its packets. -/
@[expose] def raySeedCenter (P : InwardPacketData N Λ aStar J D d)
    (i : Σ k : Fin P.count, {q : UnitSphere // q ∈ P.packets k}) : sphere (0 : Space) J :=
  ⟨J • (i.2.1 : Space), raySeed_smul_mem (zero_le_one.trans P.radius_ge_one) i.2.1⟩

/-- The central angle of two points of the sphere of radius `J > 0` is the arc of their directions.
-/
theorem raySeed_packetRoundAngle_eq (hJ : 0 < J) {x y : sphere (0 : Space) J} {p q : UnitSphere}
    (hx : (x : Space) = J • (p : Space)) (hy : (y : Space) = J • (q : Space)) :
    packetRoundAngle x y = sphericalArc p q := by
  rw [packetRoundAngle, sphericalArc, hx, hy, real_inner_smul_left, real_inner_smul_right]
  congr 1
  field_simp

/-- Section 3.3: the round distance of two different packet centers is at least `d`. Within one
chart this is the separation of the net, and between the charts it follows from the distance of the
charts. -/
theorem raySeedCenter_separated (P : InwardPacketData N Λ aStar J D d)
    ⦃i j : Σ k : Fin P.count, {q : UnitSphere // q ∈ P.packets k}⦄ (hij : i ≠ j) :
    d ≤ J * packetRoundAngle (raySeedCenter P i) (raySeedCenter P j) := by
  have hJ : 0 < J := one_pos.trans_le P.radius_ge_one
  have hdist : d / J ≤ dist i.2.1 j.2.1 := by
    obtain ⟨k, q, hq⟩ := i
    obtain ⟨k', q', hq'⟩ := j
    by_cases hk : k = k'
    · subst hk
      refine P.geometry.inner_separated k hq hq' fun h ↦ hij ?_
      subst h
      rfl
    · exact P.geometry.packets_separated hk q hq q' hq'
  rw [raySeed_packetRoundAngle_eq hJ (p := i.2.1) (q := j.2.1) rfl rfl]
  have h := (div_le_iff₀ hJ).mp (hdist.trans (dist_le_sphericalArc _ _))
  linarith only [h]

/-- The set `𝒪` of the ray geometry for the packet centers, in terms of `outerSlowCenters`. -/
theorem raySeedCenter_far_iff (P : InwardPacketData N Λ aStar J D d)
    {y : sphere (0 : Space) J} {p : UnitSphere} (hy : (y : Space) = J • (p : Space)) :
    (∀ i, d / 4 ≤ J * packetRoundAngle y (raySeedCenter P i)) ↔ p ∈ outerSlowCenters P := by
  have hJ : 0 < J := one_pos.trans_le P.radius_ge_one
  constructor
  · intro h k q hq
    have h₁ := h ⟨k, q, hq⟩
    rwa [raySeed_packetRoundAngle_eq hJ (p := p) (q := q) hy rfl] at h₁
  · rintro h ⟨k, q, hq⟩
    rw [raySeed_packetRoundAngle_eq hJ (p := p) (q := q) hy rfl]
    exact h k q hq

end NLW

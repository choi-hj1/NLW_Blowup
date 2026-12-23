module

public import NLW.Acoustic.SeedTaperParts
public import NLW.Acoustic.SeedTaperOutgoingGood
import all NLW.Acoustic.SeedTaperOutgoingGood
import NLW.Angular.FrameSupport
import Mathlib.Tactic.FieldSimp

/-! # Tapered sums over the packets

Section 3.5, the passage from the charts to the sphere. The sum over the packets of the tapered
functions of the packet charts is one function on the sphere. In each chart it is the tapered
function of the packet of the chart, since the other tapers vanish there.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

variable {ι : Type*} {N Λ : ℕ} {aStar : ℝ} (P : SeedTaperPacketFamily ι N Λ aStar)

namespace SeedTaperPacketFamily

/-- A function of the packet charts, extended by zero to the other charts. -/
@[expose] def onPackets (Φ : ∀ i, Fin (P.packet i).count → Lift → ℝ) : P.ChartIndex → Lift → ℝ
  | ⟨i, .inl k⟩, q => Φ i k q
  | ⟨_, .inr _⟩, _ => 0

/-- The tapered sum over the packets, as a function of the radial variable, the
angles and the point of space. -/
@[expose] def patchSum (Φ : ∀ i, Fin (P.packet i).count → Lift → ℝ) (i : ι) (x : ℝ) (θ : Angles)
    (v : Space) : ℝ :=
  ∑ k, radialCutoff (P.packet i).taper_pos (P.packet i).taper_lt
      (v - ((P.packet i).centers k : Space)) *
    Φ i k ((x, frameProjection ((P.packet i).centers k) (P.J i • v)),
      θ + ((Λ : ℝ) / (10 * (N : ℝ)) / P.eps i) •
        frameProjection ((P.packet i).centers k) (P.J i • v))

/-- In every chart the tapered sum is the tapered function of the chart. -/
theorem patchSum_eq (Φ : ∀ i, Fin (P.packet i).count → Lift → ℝ) {k : P.ChartIndex} {q : Lift}
    (hy : q.1.2 ∈ P.atlas.disk k) :
    P.patchSum Φ k.1 q.1.1 (q.2 - ((Λ : ℝ) / (10 * (N : ℝ)) / P.eps k.1) • q.1.2)
      (P.atlas.point k q.1.2 : Space) = P.taper k q * P.onPackets Φ k q := by
  obtain ⟨i, l | c⟩ := k
  · have hJ := P.J_pos i
    have hv : P.J i • (P.atlas.point ⟨i, .inl l⟩ q.1.2 : Space) =
        frameChart ((P.packet i).centers l) (P.J i) q.1.2 := by
      have h1 := P.atlas.coe_point hy
      change (P.atlas.point ⟨i, .inl l⟩ q.1.2 : Space) =
        (P.J i)⁻¹ • frameChart ((P.packet i).centers l) (P.J i) q.1.2 at h1
      rw [h1, smul_smul, mul_inv_cancel₀ hJ.ne', one_smul]
    unfold patchSum
    rw [Finset.sum_eq_single l (fun k _ hk ↦ by rw [P.other_cutoff hk hy, zero_mul])
      (fun h ↦ (h (Finset.mem_univ l)).elim), hv, frameProjection_frameChart, sub_add_cancel]
    rfl
  · unfold patchSum
    change _ = (0 : ℝ) * 0
    rw [mul_zero]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have h1 : radialCutoff (P.packet i).taper_pos (P.packet i).taper_lt
        ((P.atlas.point ⟨i, .inr c⟩ q.1.2 : Space) - ((P.packet i).centers k : Space)) = 0 := by
      apply radialCutoff_eq_zero
      rw [← dist_eq_norm, P.point_dist _ hy]
      exact (c.2.2.2 q.1.2 hy k).le
    exact mul_eq_zero_of_left h1 _

/-- The tapered functions of the packet charts form a family of functions on the
sphere, which belongs to the class if the functions do and `12 D ≤ J`. -/
theorem patch_good (h12 : ∀ i, 12 * P.D i ≤ P.J i)
    {Φ : ∀ i, Fin (P.packet i).count → Lift → ℝ}
    (hΦ : SeedTaperClass P.atlas.toSeedTaperWindow (P.onPackets Φ)) :
    P.atlas.Good fun k q ↦ P.taper k q * P.onPackets Φ k q :=
  ⟨(P.taper_class h12).mul hΦ, fun i x θ v ↦ P.patchSum Φ i x θ (v : Space),
    fun _ _ hq ↦ (P.patchSum_eq Φ hq.1.2).symm⟩

end SeedTaperPacketFamily

end NLW

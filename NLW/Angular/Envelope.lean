module

public import NLW.Angular.CellIntegral

import NLW.Angular.Disjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Global packet envelopes and their pointwise damping bound -/

public section

open Metric Set
open scoped BigOperators ContDiff

namespace NLW

/-- Sum the individual packet envelopes in all cells. -/
@[expose] noncomputable def angularEnvelope {n : ℕ} (S : Fin n → Finset UnitSphere)
    (lam : UnitSphere → Space → ℝ) (x : Space) : ℝ :=
  ∑ i, packetSum (S i) lam x

/-- Add the transition and core corrections to the constant background. -/
@[expose] noncomputable def angularCorrection {n : ℕ} (S : Fin n → Finset UnitSphere)
    (χ η : UnitSphere → Space → ℝ) (a C : ℝ) (b : Fin n → ℝ) (x : Space) : ℝ :=
  -2 * a + ∑ i, (-2 * (C + 1) * packetSum (S i) χ x + b i * packetSum (S i) η x)

variable {D r : ℝ} {n M : ℕ} {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere}
  {lam χ η : UnitSphere → Space → ℝ}

theorem contDiff_angularEnvelope (hcut : ∀ q, PacketCutoffs M r q (lam q) (χ q) (η q)) :
    ContDiff ℝ ∞ (angularEnvelope S lam) :=
  ContDiff.sum fun i _ => contDiff_packetSum (S i) (fun q _ => (hcut q).smooth_lam)

theorem contDiff_angularCorrection (hcut : ∀ q, PacketCutoffs M r q (lam q) (χ q) (η q))
    (a C : ℝ) (b : Fin n → ℝ) : ContDiff ℝ ∞ (angularCorrection S χ η a C b) := by
  unfold angularCorrection
  exact contDiff_const.add (ContDiff.sum fun i _ =>
    (contDiff_const.mul (contDiff_packetSum (S i) (fun q _ => (hcut q).smooth_chi))).add
      (contDiff_const.mul (contDiff_packetSum (S i) (fun q _ => (hcut q).smooth_eta))))

private theorem packetSum_eq_zero_of_far {T : Finset UnitSphere} {x : Space}
    {f : UnitSphere → Space → ℝ} (hf : ∀ q ∈ T, f q x = 0) : packetSum T f x = 0 :=
  Finset.sum_eq_zero hf

/-- Outside the union of the open packet balls the envelope vanishes and the
correction has its constant background value. -/
theorem angularEnvelope_correction_of_far
    (hcut : ∀ q, PacketCutoffs M r q (lam q) (χ q) (η q))
    (a C : ℝ) (b : Fin n → ℝ) {x : Space}
    (hx : ∀ i, ∀ q ∈ S i, r / 10 ≤ dist x (q : Space)) :
    angularEnvelope S lam x = 0 ∧ angularCorrection S χ η a C b x = -2 * a := by
  constructor
  · unfold angularEnvelope
    exact Finset.sum_eq_zero fun i _ => packetSum_eq_zero_of_far
      (fun q hq => ((hcut q).vanish_outer x (hx i q hq)).1)
  · unfold angularCorrection
    have hzero : (∑ i, (-2 * (C + 1) * packetSum (S i) χ x + b i * packetSum (S i) η x)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [packetSum_eq_zero_of_far (fun q hq => ((hcut q).vanish_outer x (hx i q hq)).2.1),
        packetSum_eq_zero_of_far (fun q hq => ((hcut q).vanish_outer x (hx i q hq)).2.2),
        mul_zero, mul_zero, add_zero]
    rw [hzero, add_zero]

/-- The global envelope takes values in the closed unit interval. -/
theorem angularEnvelope_mem_Icc (hgeom : AngularPacketGeometry D r p S) (hr : 0 < r)
    (hcut : ∀ q, PacketCutoffs M r q (lam q) (χ q) (η q)) (x : Space) :
    angularEnvelope S lam x ∈ Icc 0 1 := by
  by_cases hnear : ∃ i, ∃ q ∈ S i, dist x (q : Space) < r / 10
  · obtain ⟨i, q, hq, hx⟩ := hnear
    have heq : angularEnvelope S lam x = lam q x :=
      hgeom.sum_eq_of_mem_closedBall hr (fun _ w _ y hy => ((hcut w).vanish_outer y hy).1)
        hq (mem_closedBall.mpr (by linarith only [hx, hr]))
    rw [heq]
    exact ((hcut q).range x).1
  · have hfar : ∀ i, ∀ q ∈ S i, r / 10 ≤ dist x (q : Space) :=
      fun i q hq => le_of_not_gt (fun h => hnear ⟨i, q, hq, h⟩)
    rw [(angularEnvelope_correction_of_far hcut 0 0 (fun _ => 0) hfar).1]
    exact ⟨le_rfl, zero_le_one⟩

private theorem packetSum_eq_zero_in_other_cell (hgeom : AngularPacketGeometry D r p S)
    (hr : 0 < r) {i j : Fin n} (hji : j ≠ i) {x : UnitSphere} (hx : x ∈ angularCell p i)
    {f : UnitSphere → Space → ℝ}
    (hzero : ∀ (q : UnitSphere) (y : Space), r / 10 ≤ dist y (q : Space) → f q y = 0) :
    packetSum (S j) f (x : Space) = 0 := by
  apply packetSum_eq_zero_of_far
  intro q hq
  apply hzero
  change r / 10 ≤ dist x q
  apply le_of_not_gt
  intro hdist
  have hball : x ∈ ball q r := mem_ball.mpr (by linarith only [hr, hdist])
  exact Set.disjoint_left.mp (pairwise_disjoint_angularCell p hji)
    (hgeom.packet_subset_cell j q hq hball) hx

/-- On any cell only that cell's packet contributions enter the envelope. -/
theorem angularEnvelope_eq_packetSum_on_cell (hgeom : AngularPacketGeometry D r p S) (hr : 0 < r)
    {f : UnitSphere → Space → ℝ}
    (hzero : ∀ (q : UnitSphere) (y : Space), r / 10 ≤ dist y (q : Space) → f q y = 0)
    {i : Fin n} {x : UnitSphere} (hx : x ∈ angularCell p i) :
    angularEnvelope S f (x : Space) = packetSum (S i) f (x : Space) := by
  classical
  unfold angularEnvelope
  exact Fintype.sum_eq_single i (fun _ hj => packetSum_eq_zero_in_other_cell hgeom hr hj hx hzero)

/-- On any cell the correction is determined by its own packet functions and
its own balancing coefficient. -/
theorem angularCorrection_eq_cell (hgeom : AngularPacketGeometry D r p S) (hr : 0 < r)
    (hcut : ∀ q, PacketCutoffs M r q (lam q) (χ q) (η q))
    (a C : ℝ) (b : Fin n → ℝ) {i : Fin n} {x : UnitSphere} (hx : x ∈ angularCell p i) :
    angularCorrection S χ η a C b (x : Space) =
      -2 * a - 2 * (C + 1) * packetSum (S i) χ (x : Space) +
        b i * packetSum (S i) η (x : Space) := by
  classical
  unfold angularCorrection
  rw [Fintype.sum_eq_single i]
  · ring
  · intro j hj
    rw [packetSum_eq_zero_in_other_cell hgeom hr hj hx (fun q y hy => ((hcut q).vanish_outer y hy).2.1),
      packetSum_eq_zero_in_other_cell hgeom hr hj hx (fun q y hy => ((hcut q).vanish_outer y hy).2.2),
      mul_zero, mul_zero, add_zero]

/-- The cell correction dominates any interaction with the stated endpoint
values and upper bound on the envelope interval. -/
theorem angularEnvelope_damping_on_cell (hgeom : AngularPacketGeometry D r p S) (hr : 0 < r)
    (hcut : ∀ q, PacketCutoffs M r q (lam q) (χ q) (η q))
    {a C ℓ : ℝ} (hC : 0 ≤ C) {b : Fin n → ℝ} (hb : ∀ i, b i ∈ Icc (0 : ℝ) (1 / 2))
    {J : ℝ → ℝ} (hJ₀ : J 0 = 0) (hJ₁ : J 1 ≤ -1) (hJ : ∀ t ∈ Icc 0 1, J t ≤ C)
    (hℓ : 2 * ℓ ≤ a / 4) {i : Fin n} {x : UnitSphere} (hx : x ∈ angularCell p i) :
    2 * ℓ + J (angularEnvelope S lam (x : Space)) +
      angularCorrection S χ η a C b (x : Space) / 2 ≤ -3 * a / 4 := by
  rw [angularEnvelope_eq_packetSum_on_cell hgeom hr (fun q y hy => ((hcut q).vanish_outer y hy).1) hx,
    angularCorrection_eq_cell hgeom hr hcut a C b hx]
  by_cases hnear : ∃ q ∈ S i, dist (x : Space) (q : Space) < r / 10
  · obtain ⟨q, hq, hdist⟩ := hnear
    have hclose : (x : Space) ∈ closedBall (q : Space) (r / 5) :=
      mem_closedBall.mpr (by linarith only [hr, hdist])
    have hsingle {f : UnitSphere → Space → ℝ}
        (hzero : ∀ (w : UnitSphere) (y : Space), r / 10 ≤ dist y (w : Space) → f w y = 0) :
        packetSum (S i) f (x : Space) = f q (x : Space) :=
      (angularEnvelope_eq_packetSum_on_cell hgeom hr hzero hx).symm.trans
        (hgeom.sum_eq_of_mem_closedBall hr (fun _ w _ y hy => hzero w y hy) hq hclose)
    rw [hsingle (fun w y hy => ((hcut w).vanish_outer y hy).1),
      hsingle (fun w y hy => ((hcut w).vanish_outer y hy).2.1),
      hsingle (fun w y hy => ((hcut w).vanish_outer y hy).2.2)]
    obtain ⟨hlam, hχ, hη⟩ := (hcut q).range (x : Space)
    exact cell_balance_damping hC hlam.1 hlam.2 hχ.1 hη.1 hη.2
      ((hcut q).eta_zero_off_core _) ((hcut q).chi_one_transition _) (hJ _ hlam)
      (fun h => h ▸ hJ₀) (fun h => h ▸ hJ₁) (hb i) hℓ
  · have hfar : ∀ q ∈ S i, r / 10 ≤ dist (x : Space) (q : Space) :=
      fun q hq => le_of_not_gt (fun h => hnear ⟨q, hq, h⟩)
    rw [packetSum_eq_zero_of_far (fun q hq => ((hcut q).vanish_outer _ (hfar q hq)).1),
      packetSum_eq_zero_of_far (fun q hq => ((hcut q).vanish_outer _ (hfar q hq)).2.1),
      packetSum_eq_zero_of_far (fun q hq => ((hcut q).vanish_outer _ (hfar q hq)).2.2),
      hJ₀, mul_zero, mul_zero, add_zero, sub_zero, add_zero]
    linarith only [hℓ]

/-- The damping bound on the cells holds at every point of the sphere. -/
theorem angularEnvelope_damping (hgeom : AngularPacketGeometry D r p S) (hr : 0 < r)
    (hcut : ∀ q, PacketCutoffs M r q (lam q) (χ q) (η q))
    {a C ℓ : ℝ} (hC : 0 ≤ C) {b : Fin n → ℝ} (hb : ∀ i, b i ∈ Icc (0 : ℝ) (1 / 2))
    {J : ℝ → ℝ} (hJ₀ : J 0 = 0) (hJ₁ : J 1 ≤ -1) (hJ : ∀ t ∈ Icc 0 1, J t ≤ C)
    (hℓ : 2 * ℓ ≤ a / 4) (x : UnitSphere) :
    2 * ℓ + J (angularEnvelope S lam (x : Space)) +
      angularCorrection S χ η a C b (x : Space) / 2 ≤ -3 * a / 4 := by
  have hcover : x ∈ ⋃ i, ball (p i) (20 * D) := hgeom.outer_cover.symm ▸ mem_univ x
  obtain ⟨j, _⟩ := mem_iUnion.mp hcover
  let : Nonempty (Fin n) := ⟨j⟩
  obtain ⟨i, hi⟩ := exists_mem_angularCell p x
  exact angularEnvelope_damping_on_cell hgeom hr hcut hC hb hJ₀ hJ₁ hJ hℓ hi

end NLW

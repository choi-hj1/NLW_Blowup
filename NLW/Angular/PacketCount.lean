module

public import NLW.Angular.CapArea
public import NLW.Angular.Packets
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The number of packets per cell and null Voronoi ties -/

public section

open Filter MeasureTheory Metric Set
open scoped BigOperators

namespace NLW

/-- In each cell the number of packets is comparable to the square of the ratio
between the inner covering radius and the packet radius. -/
theorem AngularPacketGeometry.inner_card_bounds {D r : ℝ} {n : ℕ}
    {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere}
    (hgeom : AngularPacketGeometry D r p S) (hr : 0 < r) (hrD : r ≤ D) (hD : D ≤ 1)
    (i : Fin n) :
    (D / r) ^ 2 ≤ ((S i).card : ℝ) ∧ ((S i).card : ℝ) ≤ 9 * (D / r) ^ 2 := by
  have hDpos : 0 < D := hr.trans_le hrD
  have hr₂ : r ≤ 2 := hrD.trans (hD.trans (by norm_num))
  have hD₂ : D ≤ 2 := hD.trans (by norm_num)
  have hhalfpos : 0 < r / 2 := half_pos hr
  have hhalf₂ : r / 2 ≤ 2 := by linarith only [hr₂]
  have hR₂ : D + r / 2 ≤ 2 := by linarith only [hD, hrD]
  have hcover : D ^ 2 / 4 ≤ ((S i).card : ℝ) * (r ^ 2 / 4) := by
    have h := (measureReal_mono (hgeom.inner_cover i) (measure_ne_top sphereProb _)).trans
      (measureReal_biUnion_finset_le (S i) fun q => ball q r)
    simpa only [sphereProb_real_ball_eq_sq_div_four _ hr.le hr₂,
      sphereProb_real_ball_eq_sq_div_four _ hDpos.le hD₂, Finset.sum_const, nsmul_eq_mul] using h
  have hdisj : (S i : Set UnitSphere).PairwiseDisjoint (fun q => ball q (r / 2)) := by
    intro q hq w hw hqw
    apply ball_disjoint_ball
    rw [add_halves]
    exact hgeom.inner_separated i hq hw hqw
  have hsub : (⋃ q ∈ S i, ball q (r / 2)) ⊆ ball (p i) (D + r / 2) := by
    intro x hx
    obtain ⟨q, hq, hqx⟩ := mem_iUnion₂.mp hx
    apply mem_ball.mpr
    have htriangle := dist_triangle x q (p i)
    linarith only [htriangle, mem_ball.mp hqx, mem_ball.mp (hgeom.inner_subset i hq)]
  have hpack : ((S i).card : ℝ) * ((r / 2) ^ 2 / 4) ≤ (D + r / 2) ^ 2 / 4 := by
    have h := measureReal_mono hsub (measure_ne_top sphereProb _)
    rw [measureReal_biUnion_finset (μ := sphereProb) hdisj (fun _ _ => measurableSet_ball)] at h
    simpa only [sphereProb_real_ball_eq_sq_div_four _ hhalfpos.le hhalf₂,
      sphereProb_real_ball_eq_sq_div_four _ (add_pos hDpos hhalfpos).le hR₂,
      Finset.sum_const, nsmul_eq_mul] using h
  have hRpow : (D + r / 2) ^ 2 ≤ ((3 / 2 : ℝ) * D) ^ 2 :=
    pow_le_pow_left₀ (add_pos hDpos hhalfpos).le (by linarith only [hrD]) 2
  rw [div_pow]
  constructor
  · exact (div_le_iff₀ (pow_pos hr 2)).mpr (by linarith only [hcover])
  · rw [← mul_div_assoc]
    apply (le_div_iff₀ (pow_pos hr 2)).mpr
    nlinarith only [hpack, hRpow]

/-- The closed Voronoi region includes every point whose distance to the
chosen center is minimal. -/
@[expose] def angularClosedCell {ι : Type*} (p : ι → UnitSphere) (i : ι) : Set UnitSphere :=
  {x | ∀ j, dist x (p i) ≤ dist x (p j)}

theorem isClosed_angularClosedCell {ι : Type*} (p : ι → UnitSphere) (i : ι) :
    IsClosed (angularClosedCell p i) := by
  have heq : angularClosedCell p i = ⋂ j, {x | dist x (p i) ≤ dist x (p j)} := by
    ext x
    simp only [angularClosedCell, mem_ofPred_eq, mem_iInter]
  rw [heq]
  exact isClosed_iInter fun j => isClosed_le (continuous_id.dist continuous_const)
    (continuous_id.dist continuous_const)

/-- For distinct centers, tie-breaking changes a closed Voronoi cell only on a null set. -/
theorem angularCell_ae_eq_angularClosedCell {ι : Type*} [LinearOrder ι] [Countable ι]
    {p : ι → UnitSphere} (hp : Function.Injective p) (i : ι) :
    angularCell p i =ᵐ[sphereProb] angularClosedCell p i := by
  have hne : ∀ᵐ x ∂sphereProb, ∀ j : {j // j < i}, dist x (p i) ≠ dist x (p j.val) :=
    ae_all_iff.mpr fun j => ae_iff.mpr (by
      simpa only [not_not] using sphereProb_equidistant_eq_zero (hp.ne (ne_of_gt j.property)))
  filter_upwards [hne] with x hx
  exact ⟨fun h => (mem_angularCell.mp h).1, fun h =>
    mem_angularCell.mpr ⟨h, fun j hj => lt_of_le_of_ne (h j) (hx ⟨j, hj⟩)⟩⟩

/-- Integrating over the closed Voronoi cell gives the same integral as
integrating over the cell with ties assigned by index. -/
theorem setIntegral_angularCell_eq_angularClosedCell {ι E : Type*} [LinearOrder ι]
    [Countable ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ι → UnitSphere} (hp : Function.Injective p) (i : ι) (f : UnitSphere → E) :
    (∫ x in angularCell p i, f x ∂sphereProb) =
      ∫ x in angularClosedCell p i, f x ∂sphereProb :=
  setIntegral_congr_set (angularCell_ae_eq_angularClosedCell hp i)

end NLW

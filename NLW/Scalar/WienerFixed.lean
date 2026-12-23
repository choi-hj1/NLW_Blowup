module

public import NLW.Scalar.WienerSeries
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.NormNum

/-! # Fixed points in the weighted Wiener ball

Multiplying each coefficient by its weight identifies the Wiener ball with the
closed unit ball in complex `ℓ¹` on the integers.
-/

public section

namespace NLW

open Function
open scoped lp NNReal ENNReal

private theorem lp_one_pos : 0 < (1 : ℝ≥0∞).toReal := by
  simp

private theorem norm_weight_smul (a : ℝ) (j : ℤ) (z : ℂ) :
    ‖wienerWeight a j • z‖ = wienerWeight a j * ‖z‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (wienerWeight_pos a j)]

private noncomputable def toWienerLp (a : ℝ) (f : ℤ → ℂ) (hf : WienerSummable a f) :
    ℓ¹(ℤ, ℂ) :=
  ⟨fun j => wienerWeight a j • f j, Memℓp.of_summable lp_one_pos (by
    simpa only [WienerSummable, ENNReal.toReal_one, Real.rpow_one, norm_weight_smul] using hf)⟩

private noncomputable def fromWienerLp (a : ℝ) (x : ℓ¹(ℤ, ℂ)) (j : ℤ) : ℂ :=
  (wienerWeight a j)⁻¹ • x j

private theorem weight_fromWienerLp (a : ℝ) (x : ℓ¹(ℤ, ℂ)) (j : ℤ) :
    wienerWeight a j • fromWienerLp a x j = x j :=
  smul_inv_smul₀ (wienerWeight_pos a j).ne' (x j)

private theorem fromWienerLp_toWienerLp (a : ℝ) (f : ℤ → ℂ) (hf : WienerSummable a f) :
    fromWienerLp a (toWienerLp a f hf) = f :=
  funext fun j => inv_smul_smul₀ (wienerWeight_pos a j).ne' (f j)

private theorem summable_fromWienerLp (a : ℝ) (x : ℓ¹(ℤ, ℂ)) :
    WienerSummable a (fromWienerLp a x) := by
  simpa only [WienerSummable, ENNReal.toReal_one, Real.rpow_one, ← norm_weight_smul,
    weight_fromWienerLp] using x.memℓp.summable lp_one_pos

private theorem norm_WienerLp (a : ℝ) (f : ℤ → ℂ) (x : ℓ¹(ℤ, ℂ))
    (hx : ∀ j, x j = wienerWeight a j • f j) :
    ‖x‖ = wienerNorm a f := by
  simpa only [ENNReal.toReal_one, Real.rpow_one, hx, norm_weight_smul, wienerNorm]
    using lp.norm_rpow_eq_tsum lp_one_pos x

private theorem dist_toWienerLp {a : ℝ} {f g : ℤ → ℂ}
    (hf : WienerSummable a f) (hg : WienerSummable a g) :
    dist (toWienerLp a f hf) (toWienerLp a g hg) = wienerNorm a (f - g) := by
  rw [dist_eq_norm]
  apply norm_WienerLp
  intro j
  change wienerWeight a j • f j - wienerWeight a j • g j =
    wienerWeight a j • (f j - g j)
  rw [smul_sub]

private theorem dist_fromWienerLp (a : ℝ) (x y : ℓ¹(ℤ, ℂ)) :
    dist x y = wienerNorm a (fromWienerLp a x - fromWienerLp a y) := by
  rw [dist_eq_norm]
  apply norm_WienerLp
  intro j
  change x j - y j = wienerWeight a j • (fromWienerLp a x j - fromWienerLp a y j)
  rw [smul_sub, weight_fromWienerLp, weight_fromWienerLp]

/-- A self-map of the closed Wiener unit ball that contracts Wiener distances by a
factor of at most one half has a unique fixed point in the ball. -/
theorem existsUnique_wiener_fixedPoint (a : ℝ) (T : (ℤ → ℂ) → (ℤ → ℂ))
    (hmap : ∀ f, WienerSummable a f → wienerNorm a f ≤ 1 →
      WienerSummable a (T f) ∧ wienerNorm a (T f) ≤ 1)
    (hLip : ∀ f g, WienerSummable a f → wienerNorm a f ≤ 1 →
      WienerSummable a g → wienerNorm a g ≤ 1 →
      wienerNorm a (T f - T g) ≤ (1 / 2) * wienerNorm a (f - g)) :
    ∃! f, WienerSummable a f ∧ wienerNorm a f ≤ 1 ∧ T f = f := by
  let B := Metric.closedBall (0 : ℓ¹(ℤ, ℂ)) 1
  let : CompleteSpace ↥B := Metric.isClosed_closedBall.completeSpace_coe
  let : Nonempty ↥B := ⟨⟨0, Metric.mem_closedBall_self (by norm_num)⟩⟩
  have hs (x : B) : WienerSummable a (fromWienerLp a x) := summable_fromWienerLp a x
  have hb (x : B) : wienerNorm a (fromWienerLp a x) ≤ 1 := by
    rw [← norm_WienerLp a _ x (fun j => (weight_fromWienerLp a x j).symm)]
    exact mem_closedBall_zero_iff.mp x.property
  let encode (f : ℤ → ℂ) (hf : WienerSummable a f) (hn : wienerNorm a f ≤ 1) : B :=
    ⟨toWienerLp a f hf, mem_closedBall_zero_iff.mpr
      ((norm_WienerLp a f _ (fun _ => rfl)).trans_le hn)⟩
  let F (x : B) : B :=
    encode (T (fromWienerLp a x)) (hmap _ (hs x) (hb x)).1 (hmap _ (hs x) (hb x)).2
  have hF : ContractingWith (1 / 2 : ℝ≥0) F := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩
    change dist (toWienerLp a _ (hmap _ (hs x) (hb x)).1)
        (toWienerLp a _ (hmap _ (hs y) (hb y)).1) ≤
      ((1 / 2 : ℝ≥0) : ℝ) * dist (x : ℓ¹(ℤ, ℂ)) (y : ℓ¹(ℤ, ℂ))
    rw [dist_toWienerLp, dist_fromWienerLp, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    exact hLip _ _ (hs x) (hb x) (hs y) (hb y)
  let x := hF.fixedPoint F
  have hx : IsFixedPt F x := hF.fixedPoint_isFixedPt
  have decode_encode (f : ℤ → ℂ) (hf : WienerSummable a f) (hn : wienerNorm a f ≤ 1) :
      fromWienerLp a (encode f hf hn) = f := fromWienerLp_toWienerLp a f hf
  refine ⟨fromWienerLp a x, ⟨hs x, hb x, ?_⟩, ?_⟩
  · have h := congrArg (fun y : B => fromWienerLp a y) hx.eq
    simpa only [F, decode_encode] using h
  · rintro f ⟨hf, hn, hfix⟩
    let y := encode f hf hn
    have hy : IsFixedPt F y := by
      apply Subtype.ext
      apply lp.ext
      funext j
      change wienerWeight a j • T (fromWienerLp a (encode f hf hn)) j =
        wienerWeight a j • f j
      rw [decode_encode f hf hn, hfix]
    have hyx : y = x := hF.fixedPoint_unique hy
    calc
      f = fromWienerLp a y := (decode_encode f hf hn).symm
      _ = fromWienerLp a x := congrArg (fun z : B => fromWienerLp a z) hyx

end NLW

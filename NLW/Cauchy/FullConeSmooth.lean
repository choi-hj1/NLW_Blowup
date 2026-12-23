module

public import NLW.Cauchy.ConeOperator
import NLW.Cauchy.ConeSmooth
import NLW.Cauchy.Parameter
import NLW.Cauchy.WeightedCone
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic.Ring

/-! # Smoothness of the compact-cone equation by exponential conjugation -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

private theorem hasFDerivAt_weighted_cone_map (p : ℕ) (c t : ℝ) (g h : C(UnitCone, ℝ)) :
    HasFDerivAt
      (fun z : C(UnitCone, ℝ) => g - t ^ 2 • weightedCone c (coneExp (-c) * (coneExp c * z) ^ p))
      (-(t ^ 2 • (weightedCone c).comp
        ((p • (coneExp c * h) ^ (p - 1)) • ContinuousLinearMap.id ℝ C(UnitCone, ℝ)))) h := by
  let L := ContinuousLinearMap.mul ℝ C(UnitCone, ℝ) (coneExp c)
  have hpow := (L.hasFDerivAt (x := h)).pow p
  have hweight := hpow.const_mul (coneExp (-c))
  have hD := (((weightedCone c).hasFDerivAt.comp h hweight).const_smul (t ^ 2)).const_sub g
  refine hD.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro z
  change -(t ^ 2 • weightedCone c
      (coneExp (-c) * ((p • (coneExp c * h) ^ (p - 1)) * (coneExp c * z)))) =
    -(t ^ 2 • weightedCone c ((p • (coneExp c * h) ^ (p - 1)) * z))
  have hcancel : coneExp (-c) * ((p • (coneExp c * h) ^ (p - 1)) * (coneExp c * z)) =
      (p • (coneExp c * h) ^ (p - 1)) * z := by
    calc
      _ = (coneExp c * coneExp (-c)) * ((p • (coneExp c * h) ^ (p - 1)) * z) := by ac_rfl
      _ = _ := by rw [coneExp_mul_neg, one_mul]
  rw [hcancel]

private theorem norm_fderiv_weighted_cone_map_le (p : ℕ) (c t : ℝ) (g h : C(UnitCone, ℝ)) :
    ‖fderiv ℝ
      (fun z : C(UnitCone, ℝ) => g - t ^ 2 • weightedCone c (coneExp (-c) * (coneExp c * z) ^ p)) h‖ ≤
      t ^ 2 * ‖weightedCone c‖ * (p : ℝ) * ‖coneExp c * h‖ ^ (p - 1) := by
  let u := coneExp c * h
  have hpow : HasFDerivAt (fun z : C(UnitCone, ℝ) => z ^ p)
      ((p • u ^ (p - 1)) • ContinuousLinearMap.id ℝ C(UnitCone, ℝ)) u := hasFDerivAt_pow p
  have hd := (((weightedCone c).hasFDerivAt.comp u hpow).const_smul (t ^ 2)).const_sub g
  rw [(hasFDerivAt_weighted_cone_map p c t g h).fderiv]
  change ‖-(t ^ 2 • (weightedCone c).comp ((p • u ^ (p - 1)) •
    ContinuousLinearMap.id ℝ C(UnitCone, ℝ)))‖ ≤ _
  rw [← hd.fderiv]
  exact norm_fderiv_cone_map_le (weightedCone c) p t g u le_rfl

/-- A continuous solution of the compact-cone equation is smooth on every open
region where the free term is smooth. An exponential weight makes the derivative
in the fixed-point variable small at each point. -/
theorem contDiffOn_cone_fixedPoint_of_open (p : ℕ) {g u : ℝ × Space → C(UnitCone, ℝ)}
    {U : Set (ℝ × Space)} (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (hu : Continuous u)
    (heq : ∀ q ∈ U, u q = g q - q.1 ^ 2 • coneDuhamel (u q ^ p)) : ContDiffOn ℝ ∞ u U := by
  intro q hq
  let K := q.1 ^ 2 * (p : ℝ) * ‖u q‖ ^ (p - 1)
  let c := K + 1
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg p))
    (pow_nonneg (norm_nonneg _) _)
  have hc : 0 < c := add_pos_of_nonneg_of_pos hK zero_lt_one
  have hKc : K < c := lt_add_of_pos_right _ zero_lt_one
  let h := fun y => coneExp (-c) * u y
  let G := fun y : (ℝ × Space) × C(UnitCone, ℝ) =>
    coneExp (-c) * g y.1 - y.1.1 ^ 2 • weightedCone c (coneExp (-c) * (coneExp c * y.2) ^ p)
  have hh : Continuous h := continuous_const.mul hu
  have hgAt := hg.contDiffAt (hU.mem_nhds hq)
  have htime : ContDiffAt ℝ ∞ (fun y : (ℝ × Space) × C(UnitCone, ℝ) => y.1.1) (q, h q) :=
    contDiffAt_fst.comp (q, h q) contDiffAt_fst
  have hinput : ContDiffAt ℝ ∞
      (fun y : (ℝ × Space) × C(UnitCone, ℝ) => coneExp (-c) * (coneExp c * y.2) ^ p) (q, h q) :=
    contDiffAt_const.mul ((contDiffAt_const.mul contDiffAt_snd).pow p)
  have hG : ContDiffAt ℝ ∞ G (q, h q) :=
    (contDiffAt_const.mul (hgAt.comp (q, h q) contDiffAt_fst)).sub
      ((htime.pow 2).smul ((weightedCone c).contDiff.contDiffAt.comp (q, h q) hinput))
  have hfixed : ∀ᶠ y in 𝓝 q, h y = G (y, h y) := by
    refine mem_of_superset (hU.mem_nhds hq) fun y hy => ?_
    change coneExp (-c) * u y = coneExp (-c) * g y -
      y.1 ^ 2 • weightedCone c (coneExp (-c) * (coneExp c * (coneExp (-c) * u y)) ^ p)
    rw [coneExp_mul_coneExp_neg_mul]
    calc
      _ = coneExp (-c) * (g y - y.1 ^ 2 • coneDuhamel (u y ^ p)) := congrArg _ (heq y hy)
      _ = _ := by rw [mul_sub, Algebra.mul_smul_comm, coneExp_mul_coneDuhamel]
  have hnorm : ‖fderiv ℝ (fun z => G (q, z)) (h q)‖ < 1 := calc
    _ ≤ q.1 ^ 2 * ‖weightedCone c‖ * (p : ℝ) * ‖u q‖ ^ (p - 1) := by
      simpa only [G, h, coneExp_mul_coneExp_neg_mul] using
        norm_fderiv_weighted_cone_map_le p c q.1 (coneExp (-c) * g q) (h q)
    _ = K * ‖weightedCone c‖ := by dsimp only [K]; ring
    _ ≤ K * (1 / c) := mul_le_mul_of_nonneg_left (norm_weightedCone_le hc) hK
    _ = K / c := by rw [mul_one_div]
    _ < 1 := (div_lt_one hc).mpr hKc
  have hhAt := contDiffAt_fixedPoint_of_norm_fderiv_lt_one hh.continuousAt hG hfixed hnorm
  have huAt : ContDiffAt ℝ ∞ u q := by
    simpa only [h, coneExp_mul_coneExp_neg_mul] using
      (contDiffAt_const (c := coneExp c)).mul hhAt
  exact huAt.contDiffWithinAt

end NLW

end

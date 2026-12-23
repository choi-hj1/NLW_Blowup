module

public import NLW.Angular.FrameChart
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Uniform derivative bounds for the orthogonal frame lift

The planar disk uses the Euclidean radius. The derivatives use the operator norms
of the planar pair type in the definition of `frameChart`.
-/

public section

open Function Set
open scoped ContDiff BigOperators

namespace NLW

private theorem isOpen_frameChartDisk {J : ℝ} (hJ : 0 ≤ J) :
    IsOpen (frameChartDisk J) := by
  have heq : frameChartDisk J = {y : ℝ × ℝ | y.1 ^ 2 + y.2 ^ 2 < J ^ 2} := by
    ext y
    change ‖(!₂[y.1, y.2] : EuclideanSpace ℝ (Fin 2))‖ < J ↔
      y.1 ^ 2 + y.2 ^ 2 < J ^ 2
    rw [← sq_lt_sq₀ (norm_nonneg _) hJ, frameChart_pair_norm_sq]
  rw [heq]
  exact isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const

private theorem isCompact_frameChart_halfDisk :
    IsCompact {y : ℝ × ℝ | ‖(!₂[y.1, y.2] : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 / 2} := by
  let s := {y : ℝ × ℝ | ‖(!₂[y.1, y.2] : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 / 2}
  have heq : s = {y : ℝ × ℝ | y.1 ^ 2 + y.2 ^ 2 ≤ (1 / 2 : ℝ) ^ 2} := by
    ext y
    change ‖(!₂[y.1, y.2] : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 / 2 ↔
      y.1 ^ 2 + y.2 ^ 2 ≤ (1 / 2 : ℝ) ^ 2
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      two_ne_zero, frameChart_pair_norm_sq]
  have hclosed : IsClosed s := by
    rw [heq]
    exact isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  refine (isCompact_closedBall (0 : ℝ × ℝ) (1 / 2)).of_isClosed_subset hclosed ?_
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  exact max_le ((PiLp.norm_apply_le (!₂[y.1, y.2] : EuclideanSpace ℝ (Fin 2)) 0).trans hy)
    ((PiLp.norm_apply_le (!₂[y.1, y.2] : EuclideanSpace ℝ (Fin 2)) 1).trans hy)

/-- Simultaneous dilation of the chart radius and planar coordinates dilates the lift. -/
theorem frameChart_smul (p : UnitSphere) (J : ℝ) {a : ℝ} (ha : 0 ≤ a) (y : ℝ × ℝ) :
    frameChart p (a * J) (a • y) = a • frameChart p J y := by
  rw [frameChart_eq, frameChart_eq, ← map_smul]
  congr 1
  apply PiLp.ext
  intro i
  fin_cases i
  · rfl
  · rfl
  · change Real.sqrt ((a * J) ^ 2 - ((a * y.1) ^ 2 + (a * y.2) ^ 2)) =
      a * Real.sqrt (J ^ 2 - (y.1 ^ 2 + y.2 ^ 2))
    rw [show (a * J) ^ 2 - ((a * y.1) ^ 2 + (a * y.2) ^ 2) =
      a ^ 2 * (J ^ 2 - (y.1 ^ 2 + y.2 ^ 2)) by ring,
      Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

private theorem framePlanar_norm_smul (a : ℝ) (y : ℝ × ℝ) :
    ‖(!₂[(a • y).1, (a • y).2] : EuclideanSpace ℝ (Fin 2))‖ =
      |a| * ‖(!₂[y.1, y.2] : EuclideanSpace ℝ (Fin 2))‖ := by
  have hv : (!₂[(a • y).1, (a • y).2] : EuclideanSpace ℝ (Fin 2)) =
      a • !₂[y.1, y.2] := by
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  rw [hv, norm_smul, Real.norm_eq_abs]

private theorem iteratedFDeriv_comp_dilation {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) {a : ℝ} (ha : a ≠ 0) (n : ℕ) (x : E) :
    iteratedFDeriv ℝ n (fun z => f (a • z)) x =
      a ^ n • iteratedFDeriv ℝ n f (a • x) := by
  let e : E ≃L[ℝ] E :=
    { toLinearEquiv := LinearEquiv.smulOfNeZero ℝ E a ha
      continuous_toFun := continuous_const_smul a
      continuous_invFun := continuous_const_smul a⁻¹ }
  have h := e.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (mem_univ (e x)) n
  simp only [preimage_univ, iteratedFDerivWithin_univ] at h
  change iteratedFDeriv ℝ n (f ∘ e) x = _
  rw [h]
  ext v
  change iteratedFDeriv ℝ n f (a • x) (fun i => a • v i) =
    a ^ n • iteratedFDeriv ℝ n f (a • x) v
  rw [ContinuousMultilinearMap.map_smul_univ]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private noncomputable def northCenter : UnitSphere :=
  ⟨sphereNorthPole, mem_sphere_zero_iff_norm.mpr <| by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    change (0 : ℝ) ^ 2 + 0 ^ 2 + 1 ^ 2 = 1 ^ 2
    norm_num⟩

private theorem norm_iteratedFDeriv_frameChart_unit (n : ℕ) (p : UnitSphere) (y : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ n (frameChart p 1) y‖ =
      ‖iteratedFDeriv ℝ n (frameChart northCenter 1) y‖ := by
  let e := (sphereFrame northCenter).trans (sphereFrame p).symm
  have heq : frameChart p 1 = e ∘ frameChart northCenter 1 := by
    funext z
    simp only [e, comp_apply, LinearIsometryEquiv.trans_apply, frameChart,
      LinearIsometryEquiv.apply_symm_apply]
  rw [heq, e.norm_iteratedFDeriv_comp_left]

/-- Every derivative order of the frame lift has a center-independent bound on the
closed Euclidean half-disk. The radius dependence is exactly of the form `J * (J⁻¹)^n`. -/
theorem exists_norm_iteratedFDeriv_frameChart_le (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : UnitSphere) {J : ℝ}, 0 < J → ∀ y : ℝ × ℝ,
      ‖(!₂[y.1, y.2] : EuclideanSpace ℝ (Fin 2))‖ ≤ J / 2 →
      ‖iteratedFDeriv ℝ n (frameChart p J) y‖ ≤ C * (J * (J⁻¹) ^ n) := by
  have ho := isOpen_frameChartDisk (J := 1) zero_le_one
  have hc : ContinuousOn (iteratedFDeriv ℝ n (frameChart northCenter 1)) (frameChartDisk 1) := by
    refine (contDiffOn_frameChart (n := n) northCenter 1).continuousOn_iteratedFDerivWithin
      le_rfl ho.uniqueDiffOn |>.congr ?_
    intro y hy
    exact (iteratedFDerivWithin_of_isOpen n ho hy).symm
  have hs : {y : ℝ × ℝ | ‖(!₂[y.1, y.2] : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 / 2} ⊆
      frameChartDisk 1 := fun _ hy => lt_of_le_of_lt hy (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨C, hC⟩ := isCompact_frameChart_halfDisk.bddAbove_image (hc.norm.mono hs)
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  intro p J hJ y hy
  have hy' : ‖(!₂[(J⁻¹ • y).1, (J⁻¹ • y).2] : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 / 2 := by
    rw [framePlanar_norm_smul, abs_of_nonneg (inv_nonneg.mpr hJ.le)]
    calc
      _ ≤ J⁻¹ * (J / 2) := mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hJ.le)
      _ = 1 / 2 := by field_simp
  have heq : frameChart p J = fun z => J • frameChart p 1 (J⁻¹ • z) := by
    funext z
    simpa only [mul_one, smul_smul, mul_inv_cancel₀ hJ.ne', one_smul] using
      frameChart_smul p 1 hJ.le (J⁻¹ • z)
  have hdiff : ContDiffAt ℝ n (fun z : ℝ × ℝ => frameChart p 1 (J⁻¹ • z)) y :=
    (contDiffAt_frameChart p (hs hy')).comp y (contDiffAt_id.const_smul _)
  rw [heq, iteratedFDeriv_const_smul_apply' hdiff,
    iteratedFDeriv_comp_dilation _ (inv_ne_zero hJ.ne'), norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hJ,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hJ.le) _),
    norm_iteratedFDeriv_frameChart_unit]
  rw [← mul_assoc, mul_comm (max 0 C)]
  exact mul_le_mul_of_nonneg_left ((hC ⟨_, hy', rfl⟩).trans (le_max_right _ _))
    (mul_nonneg hJ.le (pow_nonneg (inv_nonneg.mpr hJ.le) _))

/-- For radii at least one, positive-order derivatives of the frame lift have
uniform bounds throughout the closed Euclidean half-disk. -/
theorem exists_norm_iteratedFDeriv_frameChart_le_of_one_le (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : UnitSphere) {J : ℝ}, 1 ≤ J → ∀ y : ℝ × ℝ,
      ‖(!₂[y.1, y.2] : EuclideanSpace ℝ (Fin 2))‖ ≤ J / 2 →
      ‖iteratedFDeriv ℝ n (frameChart p J) y‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := exists_norm_iteratedFDeriv_frameChart_le n
  refine ⟨C, hC, fun p J hJ y hy => (hb p (zero_lt_one.trans_le hJ) y hy).trans ?_⟩
  have hJpos := zero_lt_one.trans_le hJ
  have hi : 0 ≤ J⁻¹ := inv_nonneg.mpr hJpos.le
  have hipow : (J⁻¹) ^ n ≤ J⁻¹ := by
    simpa only [pow_one] using
      pow_le_pow_of_le_one hi (inv_le_one_of_one_le₀ hJ) hn
  calc
    C * (J * (J⁻¹) ^ n) ≤ C * (J * J⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hipow hJpos.le) hC
    _ = C := by rw [mul_inv_cancel₀ hJpos.ne', mul_one]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The jet of a pullback by the frame lift is bounded by a constant times any
common bound for the ambient derivatives through that order at the lifted point. -/
theorem exists_norm_iteratedFDeriv_comp_frameChart_le (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (p : UnitSphere) {J : ℝ}, 1 ≤ J → ∀ (y : ℝ × ℝ),
      ‖(!₂[y.1, y.2] : EuclideanSpace ℝ (Fin 2))‖ ≤ J / 2 →
      ∀ {f : Space → F}, ContDiff ℝ n f → ∀ {B : ℝ},
        (∀ i ≤ n, ‖iteratedFDeriv ℝ i f (frameChart p J y)‖ ≤ B) →
        ‖iteratedFDeriv ℝ n (f ∘ frameChart p J) y‖ ≤ K * B := by
  have hex (i : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      (1 ≤ i → ∀ (p : UnitSphere) {J : ℝ}, 1 ≤ J → ∀ y : ℝ × ℝ,
      ‖(!₂[y.1, y.2] : EuclideanSpace ℝ (Fin 2))‖ ≤ J / 2 →
      ‖iteratedFDeriv ℝ i (frameChart p J) y‖ ≤ C) := by
    by_cases hi : 1 ≤ i
    · obtain ⟨C, hC, hb⟩ := exists_norm_iteratedFDeriv_frameChart_le_of_one_le i hi
      exact ⟨C, hC, fun _ => hb⟩
    · exact ⟨0, le_rfl, fun h => (hi h).elim⟩
  choose C hC hb using hex
  let D := 1 + ∑ i ∈ Finset.range (n + 1), C i
  have hsum : 0 ≤ ∑ i ∈ Finset.range (n + 1), C i := Finset.sum_nonneg fun i _ => hC i
  have hD : 1 ≤ D := le_add_of_nonneg_right hsum
  refine ⟨(n.factorial : ℝ) * D ^ n,
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans hD) _), ?_⟩
  intro p J hJ y hy f hf B hB
  have hJpos := zero_lt_one.trans_le hJ
  have hhalf : J / 2 < J := div_lt_self hJpos (by norm_num)
  have hy' : y ∈ frameChartDisk J := hy.trans_lt hhalf
  have ho := isOpen_frameChartDisk hJpos.le
  have hinner (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i (frameChart p J) (frameChartDisk J) y‖ ≤ D ^ i := by
    rw [iteratedFDerivWithin_of_isOpen i ho hy']
    calc
      _ ≤ C i := hb i hi p hJ y hy
      _ ≤ ∑ j ∈ Finset.range (n + 1), C j :=
        Finset.single_le_sum (fun j _ => hC j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hin))
      _ ≤ D := le_add_of_nonneg_left zero_le_one
      _ ≤ D ^ i := by
        simpa only [pow_one] using pow_le_pow_right₀ hD hi
  have hbound := norm_iteratedFDerivWithin_comp_le hf.contDiffOn (contDiffOn_frameChart p J)
    (n := n) (N := n) le_rfl uniqueDiffOn_univ ho.uniqueDiffOn (mapsTo_univ _ _) hy'
    (fun i hi => by simpa only [iteratedFDerivWithin_univ] using hB i hi) hinner
  rw [iteratedFDerivWithin_of_isOpen n ho hy'] at hbound
  exact hbound.trans_eq (mul_right_comm _ _ _)

/-- Ambient bounds of size `B * (d⁻¹)^i` through order `n` give a pullback
bound of size `K * B * (d⁻¹)^n` whenever the physical scale `d` is at most the
sphere radius. Only the ambient jet at the physical lift of the point is needed. -/
theorem exists_norm_iteratedFDeriv_comp_frameChart_le_scaled (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (p : UnitSphere) {J d : ℝ}, 0 < d → d ≤ J → ∀ (y : ℝ × ℝ),
      ‖(!₂[y.1, y.2] : EuclideanSpace ℝ (Fin 2))‖ ≤ J / 2 →
      ∀ {f : Space → F}, ContDiff ℝ n f → ∀ {B : ℝ},
        (∀ i ≤ n, ‖iteratedFDeriv ℝ i f (frameChart p J y)‖ ≤ B * (d⁻¹) ^ i) →
        ‖iteratedFDeriv ℝ n (f ∘ frameChart p J) y‖ ≤ K * B * (d⁻¹) ^ n := by
  obtain ⟨K, hK, hb⟩ := exists_norm_iteratedFDeriv_comp_frameChart_le (F := F) n
  refine ⟨K, hK, ?_⟩
  intro p J d hd hdJ y hy f hf B hB
  let f' : Space → F := fun x => f (d • x)
  have hd' : 0 ≤ d⁻¹ := inv_nonneg.mpr hd.le
  have hrad : 1 ≤ d⁻¹ * J := by
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hd).mpr (by simpa only [one_mul] using hdJ)
  have hyd : ‖(!₂[(d⁻¹ • y).1, (d⁻¹ • y).2] : EuclideanSpace ℝ (Fin 2))‖ ≤
      (d⁻¹ * J) / 2 := by
    rw [framePlanar_norm_smul, abs_of_nonneg hd', mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hy hd'
  have hlift (z : ℝ × ℝ) : frameChart p J z = d • frameChart p (d⁻¹ * J) (d⁻¹ • z) := by
    simpa only [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul, smul_smul, one_smul] using
      frameChart_smul p (d⁻¹ * J) hd.le (d⁻¹ • z)
  have hscaled : ∀ i ≤ n,
      ‖iteratedFDeriv ℝ i f' (frameChart p (d⁻¹ * J) (d⁻¹ • y))‖ ≤ B := by
    intro i hi
    dsimp only [f']
    rw [iteratedFDeriv_comp_dilation f hd.ne', norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hd.le _), ← hlift]
    calc
      _ ≤ d ^ i * (B * (d⁻¹) ^ i) := mul_le_mul_of_nonneg_left (hB i hi) (pow_nonneg hd.le _)
      _ = B := by rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ hd.ne', one_pow, mul_one]
  have hc := hb p hrad (d⁻¹ • y) hyd (hf.comp (contDiff_id.const_smul d)) hscaled
  have heq : f ∘ frameChart p J =
      fun z => (f' ∘ frameChart p (d⁻¹ * J)) (d⁻¹ • z) := by
    funext z
    exact congrArg f (hlift z)
  rw [heq, iteratedFDeriv_comp_dilation _ (inv_ne_zero hd.ne'), norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hd' _), mul_comm (K * B)]
  exact mul_le_mul_of_nonneg_left hc (pow_nonneg hd' _)

/-- A family of physical ambient jet bounds gives a family of chart jet bounds
with the same powers of the physical scale. The ambient estimates are needed
only at points on the radius-`J` sphere. -/
theorem exists_frameChart_jet_bounds (B : ℕ → ℝ) (hB : ∀ i, 0 ≤ B i) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (p : UnitSphere) {J d : ℝ}, 0 < d → d ≤ J →
      ∀ {f : Space → F}, ContDiff ℝ ∞ f →
        (∀ (i : ℕ) (x : Space), ‖x‖ = J → ‖iteratedFDeriv ℝ i f x‖ ≤ B i * (d⁻¹) ^ i) →
        ∀ (n : ℕ) (y : ℝ × ℝ),
          ‖(!₂[y.1, y.2] : EuclideanSpace ℝ (Fin 2))‖ ≤ J / 2 →
          ‖iteratedFDeriv ℝ n (f ∘ frameChart p J) y‖ ≤ C n * (d⁻¹) ^ n := by
  choose K hK hb using fun n => exists_norm_iteratedFDeriv_comp_frameChart_le_scaled (F := F) n
  let C n := K n * ∑ i ∈ Finset.range (n + 1), B i
  refine ⟨C, fun n => mul_nonneg (hK n) (Finset.sum_nonneg fun i _ => hB i), ?_⟩
  intro p J d hd hdJ f hf hjet n y hy
  have hJpos := hd.trans_le hdJ
  have hnorm := norm_frameChart p (hy.trans (div_lt_self hJpos (by norm_num)).le)
  refine hb n p hd hdJ y hy (hf.of_le (by simp)) (B := ∑ i ∈ Finset.range (n + 1), B i) ?_
  intro i hi
  exact (hjet i _ hnorm).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => hB j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
    (pow_nonneg (inv_nonneg.mpr hd.le) _))

end NLW

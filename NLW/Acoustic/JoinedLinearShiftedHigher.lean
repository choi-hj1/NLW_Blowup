module

public import NLW.Acoustic.JoinedLinearShiftedTransfer
import all NLW.Acoustic.JoinedLinearShiftedCell
import all NLW.Acoustic.JoinedLinearShiftedTransfer
import NLW.Acoustic.JoinedLinearShiftedApprox
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transferred sources of finite regularity

Section 6.5. The joined source of a periodic function of class `C^j` which vanishes for `|Y| ≥ r`,
`0 ≤ r < R`, comes from a joined source of order `j`: the smooth approximations have transferred
sources which converge in the norm of order `j` with weight one. -/

public section

open Filter Finset Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

/-- The square integral of a function bounded by `M` almost everywhere. -/
private theorem lintegral_sq_le {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    {f : E → ℝ} {M : ℝ} (hf : ∀ᵐ z ∂μ, |f z| ≤ M) :
    ∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂μ ≤ ENNReal.ofReal ((Real.sqrt (μ univ).toReal * M) ^ 2) := by
  have h : ∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂μ ≤ ∫⁻ _z, ENNReal.ofReal (M ^ 2) ∂μ := by
    refine lintegral_mono_ae (hf.mono fun z hz => ENNReal.ofReal_le_ofReal ?_)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  refine h.trans_eq ?_
  rw [lintegral_const, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top μ _), mul_comm]

private theorem isFiniteMeasure_cellBall (R : ℝ) :
    IsFiniteMeasure (joinedCellVolume.restrict (cellBall R)) := by
  have h := (measurePreserving_cellCover R).measure_preimage
    (MeasurableSet.univ.nullMeasurableSet)
  rw [preimage_univ] at h
  exact ⟨h ▸ measure_lt_top _ _⟩

namespace JoinedParams

variable (q : JoinedParams)

/-- The points of the ball coordinates at which the slots of a transferred source are read. -/
private noncomputable def transferSet (R : ℝ) : Set Cell :=
  q.ballSet ∪ (q.pushPoint (q.transferLevel R) '' q.outerSet)

private theorem isCompact_transferSet (R : ℝ) : IsCompact (q.transferSet R) :=
  q.isCompact_ballSet.union (q.isCompact_outerSet.image
    (q.contDiff_pushPoint (q.transferLevel_pos R) (q.transferLevel_le_K R)).continuous)

/-- The norm of order `j` of a transferred source is bounded by the supremum of the Cartesian
derivatives of order at most `j` over a compact set. -/
private theorem exists_norm_transferSmooth_jet_le (R : ℝ) (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (g : cellCore R) (M : ℝ), 0 ≤ M →
      (∀ y ∈ q.transferSet R, smallJet (joinedLinearPoint y) cartesianLetter j (g : Ball) ≤ M) →
        ‖q.smoothSourceJet j none (q.transferSmooth R g)‖ ≤ C * M := by
  obtain ⟨N, hN, hslots⟩ := q.exists_norm_sourceJet_le_of_lintegral j
  obtain ⟨C₁, hC₁, h₁⟩ := boundAt_pullSmooth (D := joinedLinearBallLetter) exists_field_ballLetter
    contDiff_id q.isCompact_ballSet j
  obtain ⟨C₂, hC₂, h₂⟩ := q.boundAt_push (q.transferLevel_pos R) (q.transferLevel_le_K R)
    q.isCompact_outerSet j
  have hν : IsFiniteMeasure (q.outerMeasure none) := by
    have h := q.outerMeasure_memLp none 1
    exact ⟨((memLp_const_iff (c := (1 : ℝ)) ENNReal.ofNat_ne_top).1 h).resolve_left one_ne_zero⟩
  let A := Real.sqrt (q.ballMeasure none univ).toReal * C₁
  let B := Real.sqrt (q.outerMeasure none univ).toReal * C₂
  have hA : 0 ≤ A := mul_nonneg (Real.sqrt_nonneg _) hC₁
  have hB : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) hC₂
  refine ⟨N * (A + B), by positivity, fun g M hM hg => ?_⟩
  rw [mul_assoc]
  refine hslots (q.transferSmooth R g).1 _ (by positivity) ?_ ?_
  · refine (lintegral_sq_le (M := C₁ * M) ?_).trans (ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (by positivity) ?_ 2))
    · filter_upwards [q.ae_ballMeasure none] with y hy
      rw [abs_of_nonneg (smallJet_nonneg _ _ _ _)]
      exact (h₁ y hy (g : Ball)).trans (mul_le_mul_of_nonneg_left (hg y (Or.inl hy)) hC₁)
    · rw [← mul_assoc, add_mul]
      exact le_add_of_nonneg_right (mul_nonneg hB hM)
  · refine (lintegral_sq_le (M := C₂ * M) ?_).trans (ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (by positivity) ?_ 2))
    · filter_upwards [q.ae_outerMeasure none] with z hz
      rw [abs_of_nonneg (smallJet_nonneg _ _ _ _)]
      exact (h₂ z hz (g : Ball)).trans
        (mul_le_mul_of_nonneg_left (hg _ (Or.inr ⟨z, hz, rfl⟩)) hC₂)
    · rw [← mul_assoc, add_mul]
      exact le_add_of_nonneg_left (mul_nonneg hA hM)

private theorem tendsto_rate (C : ℝ) :
    Tendsto (fun n : ℕ => C * (1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa using (h.add h).const_mul C

/-- Section 6.5: the transferred source of a periodic function of class `C^j` which vanishes for
`|Y| ≥ r`, `0 ≤ r < R`, is the source of order zero of a joined source of order `j`. -/
theorem exists_source_of_contDiff {j : ℕ} {G : Cell → ℝ} (hG : ContDiff ℝ j G)
    (h₀ : Periodic G ((1, 0), 0)) (h₁ : Periodic G ((0, 1), 0)) {r R : ℝ} (hr₀ : 0 ≤ r) (hr : r < R)
    (hzero : ∀ y : Cell, r ≤ ‖y.2‖ → G y = 0) : ∃ h : q.Source j none,
      q.lowerSource (Nat.zero_le j) none h = q.transfer R (shiftedCloseSource R G) := by
  let box : Set Cell := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ Metric.closedBall (0 : Space) R
  have hbox : IsCompact box := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)
  obtain ⟨C, g, hC, hval, hjet⟩ := exists_cellCore_approximation hG h₀ h₁ hr₀ hr hzero
    ((q.isCompact_transferSet R).union hbox)
  obtain ⟨D, hD, hnorm⟩ := q.exists_norm_transferSmooth_jet_le R j
  -- the sources of order `j` form a Cauchy sequence
  let s (n : ℕ) : q.Source j none :=
    joinedHigherSourceOf (V := q.sourceSpace) (q.smoothSourceJet j none) (q.transferSmooth R (g n))
  have hs : CauchySeq s := by
    refine cauchySeq_of_le_tendsto_0 _ (fun n m N hn hm => ?_) (tendsto_rate (D * C))
    have hrate {n : ℕ} (hn : N ≤ n) : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by
        have : (N : ℝ) ≤ n := by exact_mod_cast hn
        linarith)
    have hsub : s n - s m = joinedHigherSourceOf (V := q.sourceSpace) (q.smoothSourceJet j none)
        (q.transferSmooth R (g n - g m)) := by
      rw [map_sub, map_sub]
    rw [dist_eq_norm, hsub]
    refine (hnorm (g n - g m) _ (by positivity) fun y hy => hjet n m y (Or.inl hy)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add (hrate hn) (hrate hm)) hC) hD
  obtain ⟨h, hh⟩ := cauchySeq_tendsto_of_complete hs
  refine ⟨h, ?_⟩
  have hlim := ((q.lowerSource (Nat.zero_le j) none).continuous.tendsto h).comp hh
  -- the functions converge in `L²`
  have hGc : Continuous G := hG.continuous
  have hmem := memLp_shiftedClosePeriodicDescent hGc R
  have hsrc : shiftedCloseSource R G = hmem.toLp _ := by
    unfold shiftedCloseSource
    rw [dite_eq_left hmem]
  have hfin := isFiniteMeasure_cellBall R
  let V := Real.sqrt (joinedCellVolume.restrict (cellBall R) univ).toReal
  have hL : Tendsto (fun n => coreToLp R (cellCoreEquiv R (g n))) atTop
      (𝓝 (shiftedCloseSource R G)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hV : Tendsto (fun n : ℕ => V * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul V
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hV
    have hdiff : coreToLp R (cellCoreEquiv R (g n)) - shiftedCloseSource R G =
        ((memLp_dirichletCore (cellCoreEquiv R (g n))).sub hmem).toLp _ := by
      rw [hsrc]
      exact (MemLp.toLp_sub (memLp_dirichletCore (cellCoreEquiv R (g n))) hmem).symm
    rw [hdiff]
    refine norm_toLp_le_of_cover _ (f := fun y => ((g n : Ball) : Cell → ℝ) y - G y) (fun y => ?_)
      (by positivity) (lintegral_sq_le ?_)
    · change (cellCoreEquiv R (g n)).val (periodicEnergyCover y) -
        shiftedClosePeriodicDescent G (periodicEnergyCover y) = _
      rw [cellCoreEquiv_cover, shiftedClosePeriodicDescent_cover h₀ h₁]
    · have hcell : ∀ᵐ y ∂joinedCellVolume, y.1 ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
        refine Measure.quasiMeasurePreserving_fst.ae ?_
        rw [smallTorusMeasure, Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
      filter_upwards [ae_restrict_of_ae hcell, ae_restrict_mem (measurableSet_cellBall R)]
        with y hy hy'
      exact hval n y (Or.inr ⟨hy, mem_closedBall_zero_iff.2 hy'⟩)
  refine tendsto_nhds_unique hlim ?_
  refine (((q.transfer R).continuous.tendsto _).comp hL).congr fun n => ?_
  change q.transfer R (coreToLp R (cellCoreEquiv R (g n))) =
    q.lowerSource (Nat.zero_le j) none (s n)
  rw [q.transfer_core]
  exact Subtype.ext
    (q.lowerSourceSlots_smoothJet (Nat.zero_le j) none (q.transferSmooth R (g n))).symm

end JoinedParams

end NLW

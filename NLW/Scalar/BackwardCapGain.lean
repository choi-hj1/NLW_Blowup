module

public import NLW.Scalar.BackwardCapConvergence
public import NLW.Scalar.BackwardCapLimit

import NLW.Scalar.BackwardCapWeight
import NLW.Scalar.BackwardSmoothWeight
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Capped Sobolev estimates on the completed backward wave graph -/

public section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "μ[" a "]" => backwardSourceMeasure a

variable {h δ γ a : ℝ} {S t : ℕ → ℝ}

local notation "W" => backwardWaveWeight h δ γ S t
local notation "V[" A "]" => (fun s : ℝ ↦ sourceScheduleScale h δ s ^ (-(A) : ℝ))
local notation "L²" => Lp ℂ 2 (μ[a])
local notation "N" => (fun F : ST → ℂ ↦ lpNorm F 2 (μ[a]))

private theorem measurable_inv_scale_pow (hh : 0 < h) (A : ℝ) : Measurable V[A] := by
  have hH : Continuous (sourceScheduleScale h δ) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  exact (hH.rpow_const (fun s ↦ Or.inl (mul_pos hh (Real.exp_pos (-δ * s))).ne')).measurable

private theorem aestronglyMeasurable_backwardDecode
    (ht : ∀ i, 0 < t i) (hS : Tendsto S atTop atTop) (loss : ℤ) (u : L²) :
    AEStronglyMeasurable (backwardDecode W loss u) (μ[a]) :=
  (measurable_backwardTotalWeight (loss := loss) (U := W) fun p _ ↦
    measurable_backwardWaveWeight ht hS p.2).inv.aestronglyMeasurable.smul
    (Lp.aestronglyMeasurable u)

/-- At fixed cap, the decoded profile belongs to joint L² and its Sobolev norm
is continuous in the base encoding. -/
theorem memLp_tendsto_lpNorm_backwardDecodedCappedWeight
    {ι : Type*} {l : Filter ι}
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hS : Tendsto S atTop atTop)
    (ha : Real.log h / δ < a) (A : ℝ) (loss : ℤ) (j : ℕ) (hj : (j : ℤ) ≤ 4 - loss)
    (k : ℕ) {R : ℝ} (hR : 0 ≤ R) {u : ι → L²} {v : L²} (hu : Tendsto u l (𝓝 v)) :
    MemLp (fun q ↦ backwardCappedWeight V[A] j k R q • backwardDecode W loss v q) 2 (μ[a]) ∧
    Tendsto (fun i ↦ N (fun q ↦ backwardCappedWeight V[A] j k R q •
      backwardDecode W loss (u i) q)) l
      (𝓝 (N (fun q ↦ backwardCappedWeight V[A] j k R q • backwardDecode W loss v q))) := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_inv_rpow_pow_cap_le_mul_backwardTotalWeight (γ := γ) hh hδ ht hS ha A
  have hK : 0 ≤ C * R ^ k := mul_nonneg hC.le (pow_nonneg hR _)
  have hpos := ae_backwardWaveWeight_pos_backwardSourceMeasure
    (γ := γ) (A := S) (t := t) hh hδ ha
  have hbase (w : L²) : MemLp (backwardEncode W loss (backwardDecode W loss w)) 2 (μ[a]) :=
    (Lp.memLp w).ae_eq (backwardEncode_decode_ae hpos).symm
  have hle : ∀ᵐ q ∂μ[a], |backwardCappedWeight V[A] j k R q| ≤
      (C * R ^ k) * |backwardTotalWeight W loss q| := by
    filter_upwards [hpos, ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with q hq hqa
    have hV : 0 ≤ V[A] q.1 := Real.rpow_nonneg (mul_pos hh (Real.exp_pos _)).le _
    have hbr := japaneseBracket_pos q.2
    rw [abs_of_nonneg (backwardTotalWeight_pos hq).le, backwardCappedWeight,
      backwardBracketWeight, zpow_natCast, abs_of_nonneg
        (mul_nonneg (mul_nonneg hV (pow_nonneg hbr.le _))
          (pow_nonneg (le_min hbr.le hR) _))]
    exact hbound loss j hj R hR k q hqa.1.le
  have hlim : Tendsto (fun i ↦ N (fun q ↦ backwardTotalWeight W loss q •
      (backwardDecode W loss (u i) q - backwardDecode W loss v q))) l (𝓝 0) := by
    have he (i : ι) : N (fun q ↦ backwardTotalWeight W loss q •
        (backwardDecode W loss (u i) q - backwardDecode W loss v q)) = ‖u i - v‖ :=
      (memLp_backwardEncode_sub_and_lpNorm hpos
        (backwardEncode_decode_ae hpos (loss := loss) (u := u i)).symm).2
    simpa only [he, sub_self, norm_zero] using
      (hu.sub (tendsto_const_nhds (x := v))).norm
  have hm := aestronglyMeasurable_backwardDecode (h := h) (δ := δ) (γ := γ) (a := a) ht hS loss
  have hA := measurable_inv_scale_pow (δ := δ) hh A
  exact ⟨(memLp_lpNorm_weighted_le_of_abs_le hK
      (measurable_backwardCappedWeight hA j k R) (hm v) (hbase v) hle).1,
    tendsto_lpNorm_weighted_of_abs_le hK (measurable_backwardCappedWeight hA j k R)
      (fun i ↦ hm (u i)) (hm v) (fun i ↦ hbase (u i)) (hbase v) hle hlim⟩

/-- A larger inverse-scale exponent and bracket order control the smaller
weighted source norm on the late tail. -/
theorem memLp_lpNorm_backwardBracketWeight_of_le
    (hh : 0 < h) (hδ : 0 < δ) (ha : Real.log h / δ < a)
    {A B : ℝ} (hAB : A ≤ B) {j k : ℤ} (hjk : j ≤ k) {F : ST → ℂ}
    (hF : AEStronglyMeasurable F (μ[a]))
    (hfull : MemLp (fun q ↦ backwardBracketWeight V[B] k q • F q) 2 (μ[a])) :
    MemLp (fun q ↦ backwardBracketWeight V[A] j q • F q) 2 (μ[a]) ∧
      N (fun q ↦ backwardBracketWeight V[A] j q • F q) ≤
        N (fun q ↦ backwardBracketWeight V[B] k q • F q) := by
  have hle : ∀ᵐ q ∂μ[a], |backwardBracketWeight V[A] j q| ≤
      1 * |backwardBracketWeight V[B] k q| := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with q hq
    have hH : 0 < sourceScheduleScale h δ q.1 := mul_pos hh (Real.exp_pos _)
    have hlog := (log_inv_sourceScheduleScale_pos_iff hh hδ).2 (ha.trans hq.1)
    have hsmall : sourceScheduleScale h δ q.1 ≤ 1 := by
      rw [Real.log_inv, Left.neg_pos_iff] at hlog
      exact ((Real.log_neg_iff hH).mp hlog).le
    have hbr := japaneseBracket_pos q.2
    rw [one_mul, backwardBracketWeight, backwardBracketWeight,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hH.le _) (zpow_nonneg hbr.le _)),
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hH.le _) (zpow_nonneg hbr.le _))]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hH hsmall (neg_le_neg hAB))
      (zpow_le_zpow_right₀ (one_le_japaneseBracket _) hjk)
      (zpow_nonneg hbr.le _) (Real.rpow_nonneg hH.le _)
  simpa only [one_mul] using memLp_lpNorm_weighted_le_of_abs_le zero_le_one
    (measurable_backwardBracketWeight (measurable_inv_scale_pow hh A) j) hF hfull hle

private theorem lpNorm_cappedWeight_congr {V : ℝ → ℝ} {j : ℤ} {k : ℕ} {R : ℝ}
    {F G : ST → ℂ} (hFG : F =ᵐ[μ[a]] G) :
    N (fun q ↦ backwardCappedWeight V j k R q • F q) =
      N (fun q ↦ backwardCappedWeight V j k R q • G q) := by
  dsimp only
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae
    (hFG.mono fun q hq ↦ congrArg (backwardCappedWeight V j k R q • ·) hq))

section Wave

variable (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hS : Tendsto S atTop atTop)
variable (ha : Real.log h / δ < a)
variable {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
variable (b : ℝ) (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))

local notation "Ltest" => backwardWaveEncodedRealLinear (γ := γ) b hB hd hh hδ ht hS ha
local notation "Ztest" => backwardWaveEncodedField (γ := γ) hh hδ ht hS ha
local notation "DtTest" => backwardWaveEncodedTimeDerivative (γ := γ) hh hδ ht hS ha
local notation "wave" => backwardTestWave B (backwardHalfDivergenceShift B b) d
local notation "cap[" A "," j "," k "," R "]" => backwardCappedWeight V[A] j k R
local notation "full[" A "," j "]" => backwardBracketWeight V[A] j

/-- A uniform smooth-test estimate with a frequency cap extends to the completed
inverse graph. Extra source integrability at order k and exponent D gives the
uncapped order k + 1 for the field and order k for its physical time derivative. -/
theorem backwardWavePhysicalOutputs_capped_gain
    (G : L² →L[ℝ] (L² × L²))
    (hgraph : closure (range (fun z : backwardWaveTestSpace ↦ (Ltest z, (Ztest z, DtTest z)))) =
      (fun y ↦ G y).graph)
    (k : ℕ) (A D C : ℝ) (hC : 0 ≤ C) (E : ℕ → ℝ)
    (hE : ∀ i ≤ k, E i ≤ D)
    (hest : ∀ (R : ℝ), 1 ≤ R → ∀ z : backwardWaveTestSpace,
      N (fun q ↦ cap[A, 1, k, R] q • backwardWaveSpatialFourier z q) +
        N (fun q ↦ cap[A, 0, k, R] q •
          backwardWaveSpatialFourier (backwardWavePhysicalTimeDerivative z) q) ≤
      C * ∑ i ∈ Finset.range (k + 1),
        N (fun q ↦ cap[E i, 0, i, R] q • backwardWaveSpatialFourier (wave z) q))
    (y : L²)
    (hy : MemLp (fun q ↦ full[D, (k : ℤ)] q • backwardDecode W 1 y q) 2 (μ[a])) :
    let F := fun q ↦ full[A, (k : ℤ) + 1] q • backwardDecode W 0 (G y).1 q
    let T := fun q ↦ full[A, (k : ℤ)] q • backwardDecode W 1 (G y).2 q
    let bound := C * (k + 1 : ℝ) * N (fun q ↦ full[D, (k : ℤ)] q • backwardDecode W 1 y q)
    (MemLp F 2 (μ[a]) ∧ N F ≤ bound) ∧ (MemLp T 2 (μ[a]) ∧ N T ≤ bound) := by
  dsimp only
  obtain ⟨z, _, _, hz, _, _⟩ :=
    exists_backwardWavePhysicalOutputs_approximation hh hδ ht hS ha b hB hd G hgraph y
  have hzL : Tendsto (fun n ↦ Ltest (z n)) atTop (𝓝 y) := (continuous_fst.tendsto (y, G y)).comp hz
  have hzout := (continuous_snd.tendsto (y, G y)).comp hz
  have hzZ : Tendsto (fun n ↦ Ztest (z n)) atTop (𝓝 (G y).1) := (continuous_fst.tendsto (G y)).comp hzout
  have hzDt : Tendsto (fun n ↦ DtTest (z n)) atTop (𝓝 (G y).2) := (continuous_snd.tendsto (G y)).comp hzout
  have hpos := ae_backwardWaveWeight_pos_backwardSourceMeasure
    (γ := γ) (A := S) (t := t) hh hδ ha
  have hsource := aestronglyMeasurable_backwardDecode (h := h) (δ := δ) (γ := γ) ht hS 1 y
  have hcap (R : ℝ) (hR : 1 ≤ R) :
      (MemLp (fun q ↦ cap[A, 1, k, R] q • backwardDecode W 0 (G y).1 q) 2 (μ[a]) ∧
      MemLp (fun q ↦ cap[A, 0, k, R] q • backwardDecode W 1 (G y).2 q) 2 (μ[a])) ∧
      (N (fun q ↦ cap[A, 1, k, R] q • backwardDecode W 0 (G y).1 q) +
      N (fun q ↦ cap[A, 0, k, R] q • backwardDecode W 1 (G y).2 q) ≤
        C * (k + 1 : ℝ) * N (fun q ↦ full[D, (k : ℤ)] q • backwardDecode W 1 y q)) := by
    have hR₀ := zero_le_one.trans hR
    obtain ⟨hmemZ, hlimZ⟩ := memLp_tendsto_lpNorm_backwardDecodedCappedWeight (γ := γ) hh hδ ht hS ha
      A 0 1 (by decide) k hR₀ hzZ
    obtain ⟨hmemDt, hlimDt⟩ := memLp_tendsto_lpNorm_backwardDecodedCappedWeight (γ := γ) hh hδ ht hS ha
      A 1 0 (by decide) k hR₀ hzDt
    have hlimL (i : ℕ) := (memLp_tendsto_lpNorm_backwardDecodedCappedWeight (γ := γ) hh hδ ht hS ha
      (E i) 1 0 (by decide) i hR₀ hzL).2
    have hlimSum := (tendsto_finsetSum (Finset.range (k + 1)) (fun i _ ↦ hlimL i)).const_mul C
    refine ⟨⟨hmemZ, hmemDt⟩, (le_of_tendsto_of_tendsto (hlimZ.add hlimDt) hlimSum
      (Eventually.of_forall fun n ↦ ?_)).trans ?_⟩
    · have hZ := backwardDecode_ae_of_backwardEncode hpos
        (backwardWaveEncodedField_ae (γ := γ) hh hδ ht hS ha (z n))
      have hDt := backwardDecode_ae_of_backwardEncode hpos
        (backwardWaveEncodedTimeDerivative_ae (γ := γ) hh hδ ht hS ha (z n))
      have hL := backwardDecode_ae_of_backwardEncode hpos
        (backwardWaveEncodedRealLinear_ae (γ := γ) hh hδ ht hS ha b hB hd (z n))
      simpa only [Int.natCast_zero, Int.natCast_one, lpNorm_cappedWeight_congr hZ, lpNorm_cappedWeight_congr hDt,
        lpNorm_cappedWeight_congr hL] using hest R hR (z n)
    · rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hC
      calc
        _ ≤ ∑ _i ∈ Finset.range (k + 1),
            N (fun q ↦ full[D, (k : ℤ)] q • backwardDecode W 1 y q) := by
          apply Finset.sum_le_sum
          intro i hi
          have hik := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hfull := memLp_lpNorm_backwardBracketWeight_of_le hh hδ ha (hE i hik)
            (show (i : ℤ) ≤ k from Int.ofNat_le.mpr hik) hsource hy
          have hfull' := hfull.1
          rw [← zero_add (i : ℤ)] at hfull'
          exact (memLp_lpNorm_backwardCappedWeight_le 0 i hR₀
            (measurable_inv_scale_pow hh (E i)) hsource hfull').2.trans
              (by simpa only [zero_add] using hfull.2)
        _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one]
  have hbound : 0 ≤ C * (k + 1 : ℝ) *
      N (fun q ↦ full[D, (k : ℤ)] q • backwardDecode W 1 y q) :=
    mul_nonneg (mul_nonneg hC (add_nonneg (Nat.cast_nonneg k) zero_le_one)) lpNorm_nonneg
  have hweight := measurable_inv_scale_pow (δ := δ) hh A
  constructor
  · have hg := memLp_lpNorm_backwardBracketWeight_le_of_eventually_capped 1 k hweight
      (aestronglyMeasurable_backwardDecode (h := h) (δ := δ) (γ := γ) ht hS 0 (G y).1) hbound
      ((eventually_ge_atTop (1 : ℝ)).mono fun R hR ↦
        ⟨(hcap R hR).1.1, (le_add_of_nonneg_right lpNorm_nonneg).trans (hcap R hR).2⟩)
    simpa only [add_comm (1 : ℤ)] using hg
  · have hg := memLp_lpNorm_backwardBracketWeight_le_of_eventually_capped 0 k hweight
      (aestronglyMeasurable_backwardDecode (h := h) (δ := δ) (γ := γ) ht hS 1 (G y).2) hbound
      ((eventually_ge_atTop (1 : ℝ)).mono fun R hR ↦
        ⟨(hcap R hR).1.2, (le_add_of_nonneg_left lpNorm_nonneg).trans (hcap R hR).2⟩)
    simpa only [zero_add] using hg

end Wave
end NLW

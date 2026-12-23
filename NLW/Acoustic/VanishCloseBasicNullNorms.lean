module

public import NLW.Acoustic.VanishCloseBasicNullResidual

import NLW.Acoustic.VanishCloseRowsEvolution
import NLW.Scalar.AdjointCarrierCycles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The residual of the cut test

Compare (8.16), where the commutators are bounded. Here the cutoff is a dyadic average, and they are
small: the residual of the cut test is bounded by the residual of the test, by its norm, and by the
small constant `ε` of the symbol times the gradient norm and the truncated velocity norm.

* `BasicNullPair.scalarL2Norm_le`: the norm of the cut test.
* `BasicNullPair.scalarL2Norm_operator_le`: the residual.
-/

public section

noncomputable section

open Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "Fo" => scalarSpatialFourier
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))

/-- Domination in `L²` by a real function. -/
theorem basicNull_lpNorm_le {f : ST → ℂ} {D : ST → ℝ} (hf : AEStronglyMeasurable f MST) (hD : MemLp D 2 MST)
    (h : ∀ p, ‖f p‖ ≤ D p) : MemLp f 2 MST ∧ lpNorm f 2 MST ≤ lpNorm D 2 MST := by
  have hfm : MemLp f 2 MST := hD.mono' hf (.of_forall h)
  refine ⟨hfm, ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hD.eLpNorm_ne_top (eLpNorm_mono_real hf h)

theorem basicNull_lpNorm_const_mul {C : ℝ} (hC : 0 ≤ C) (f : ST → ℝ) :
    lpNorm (fun p ↦ C * f p) 2 MST = C * lpNorm f 2 MST := by
  rw [show (fun p ↦ C * f p) = C • f from rfl, lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hC]

theorem basicNull_scalarL2Norm_eq {f : ST → ℂ} (hf : AEStronglyMeasurable f MST) :
    scalarL2Norm f = lpNorm f 2 MST := by
  rw [← Measure.volume_eq_prod] at hf ⊢
  exact scalarL2Norm_eq_lpNorm hf

namespace BasicNullPair

variable {m : Space → ℂ} {ε h δ : ℝ} {v v' : CT → ℂ}

theorem scalarL2Norm_le (S : BasicNullPair m ε h δ v v') : scalarL2Norm v' ≤ 2 * scalarL2Norm v := by
  obtain ⟨hm, -, h₂, hn⟩ := memLp_scalarSpatialFourier_of_continuous S.smooth.continuous S.compact
  obtain ⟨hm', -, h₂', hn'⟩ := memLp_scalarSpatialFourier_of_continuous S.smooth'.continuous S.compact'
  rw [← hn, ← hn']
  have h := basicNull_lpNorm_le (D := fun p ↦ 2 * ‖Fo v p‖) hm'.aestronglyMeasurable (h₂.norm.const_mul 2)
    fun p ↦ by
      rw [show Fo v' p = _ from S.fourier p.1 p.2, norm_mul]
      exact mul_le_mul_of_nonneg_right (S.symbol.bound _) (norm_nonneg _)
  refine h.2.trans_eq ?_
  rw [basicNull_lpNorm_const_mul zero_le_two, lpNorm_norm h₂.aestronglyMeasurable]

private theorem scalarL2Norm_mul_le {W : CT → ℝ} (hW : Continuous W) {J : ℝ} (hJ : ∀ x, |W x| ≤ J) {u : CT → ℂ}
    (hu : Continuous u) (hc : HasCompactSupport u) :
    scalarL2Norm (fun x ↦ (W x : ℂ) * u x) ≤ J * scalarL2Norm u := by
  have hJ₀ : 0 ≤ J := (abs_nonneg _).trans (hJ 0)
  unfold scalarL2Norm
  rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (integral_nonneg fun x ↦ sq_nonneg _),
    ← integral_const_mul]
  have hof : Continuous fun x ↦ (W x : ℂ) := Complex.continuous_ofReal.comp hW
  have hi {f : CT → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f) : Integrable fun x ↦ ‖f x‖ ^ 2 :=
    (hf.norm.pow 2).integrable_of_hasCompactSupport (hfc.mono fun x hx hz ↦ hx (by simp [hz]))
  refine integral_mono (hi (hof.mul hu) hc.mul_left) ((hi hu hc).const_mul _) fun x ↦ ?_
  dsimp only
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hJ x) 2) (sq_nonneg _)

private theorem isTest_operator {B : Fin 3 → CT → ℝ} {g : Fin 3 → Fin 3 → CT → ℝ} {V : CT → ℝ} (c : ℝ)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) {γ : Fin 3 → Fin 3 → CT → ℝ} (hγ : ∀ i j, ContDiff ℝ ∞ (γ i j))
    (hg : ∀ i j x, g i j x = (if i = j then 1 else 0) + γ i j x)
    (ha : ∀ α, ContDiff ℝ ∞ (basicNullCoefficient B γ c α)) (hV : Continuous V) {u : CT → ℂ}
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    Continuous (scalarShiftedOperator B g V c u) ∧ HasCompactSupport (scalarShiftedOperator B g V c u) := by
  have hd (α : BasicNullIndex) := basicNullDerivative_test hu hc α
  have hof {a : CT → ℝ} (ha : Continuous a) : Continuous fun x ↦ (a x : ℂ) := Complex.continuous_ofReal.comp ha
  have htt := basicNull_smooth_time (basicNull_smooth_time hu)
  have httc := basicNull_compact_time (basicNull_compact_time hc)
  rw [funext fun x ↦ scalarShiftedOperator_eq_sum hB hγ hg V c hu x]
  constructor
  · exact (htt.continuous.add (continuous_finsetSum _ fun α _ ↦
      (hof (continuous_const.add (ha α).continuous)).mul (hd α).1.continuous)).add ((hof hV).mul hu.continuous)
  · refine HasCompactSupport.intro ((httc.isCompact.union (isCompact_iUnion fun α ↦
      (hd α).2.isCompact)).union hc.isCompact) fun x hx ↦ ?_
    simp only [mem_union, mem_iUnion, not_or, not_exists] at hx
    rw [image_eq_zero_of_notMem_tsupport hx.1.1, image_eq_zero_of_notMem_tsupport hx.2,
      Finset.sum_eq_zero fun α _ ↦ by rw [image_eq_zero_of_notMem_tsupport (hx.1.2 α), mul_zero]]
    simp

variable {B : Fin 3 → CT → ℝ} {g γ : Fin 3 → Fin 3 → CT → ℝ} {r : ℝ → ℝ} {W : CT → ℝ} {c : ℝ}

/-- Compare (8.16): the residual of the cut test. -/
theorem scalarL2Norm_operator_le (S : BasicNullPair m ε h δ v v') (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hγ : ∀ i j, ContDiff ℝ ∞ (γ i j)) (hg : ∀ i j x, g i j x = (if i = j then 1 else 0) + γ i j x)
    (ha : ∀ α, ContDiff ℝ ∞ (basicNullCoefficient B γ c α)) (hr : Continuous r) (hW : Continuous W)
    {J : ℝ} (hJ : ∀ x, |W x| ≤ J) {K : Set Space} (hK : IsCompact K)
    (haK : ∀ α t, ∀ y ∉ K, basicNullCoefficient B γ c α (scalarSliceMap t y) = 0) {A : ℝ} (hA : 0 ≤ A)
    (haA : ∀ α t ξ, ‖𝓕 (fun y : Space ↦ ((basicNullCoefficient B γ c α (scalarSliceMap t y) : ℝ) : ℂ)) ξ‖ ≤
      A * japaneseBracket ξ ^ (-12 : ℤ)) :
    scalarL2Norm (scalarShiftedOperator B g (fun x ↦ r x.1 + W x) c v') ≤
      2 * scalarL2Norm (scalarShiftedOperator B g (fun x ↦ r x.1 + W x) c v) +
        basicNullCommutatorConstant δ c A * (ε * ((1 + basicNullMass) *
          (adjointBracketNorm v + adjointTruncatedTimeNorm (carrierScale h δ) v))) + 4 * J * scalarL2Norm v := by
  have hV : Continuous fun x : CT ↦ r x.1 + W x := (hr.comp continuous_fst).add hW
  have hε := S.const_nonneg
  have hJ₀ : 0 ≤ J := (abs_nonneg _).trans (hJ 0)
  have hδ := S.damping
  have hC : 0 ≤ basicNullCommutatorConstant δ c A := by
    have : 0 ≤ ∑ α, |basicNullConstant c α| := Finset.sum_nonneg fun α _ ↦ abs_nonneg _
    unfold basicNullCommutatorConstant
    positivity
  have hHc : Continuous (carrierScale h δ) := by unfold carrierScale; fun_prop
  have hH₀ (s : ℝ) : 0 ≤ carrierScale h δ s := (S.carrier_pos s).le
  obtain ⟨hPc, hPs⟩ := isTest_operator c hB hγ hg ha hV S.smooth S.compact
  obtain ⟨hPc', hPs'⟩ := isTest_operator c hB hγ hg ha hV S.smooth' S.compact'
  have hof : Continuous fun x ↦ (W x : ℂ) := Complex.continuous_ofReal.comp hW
  have hWc : Continuous fun x ↦ (W x : ℂ) * v x := hof.mul S.smooth.continuous
  have hWc' : Continuous fun x ↦ (W x : ℂ) * v' x := hof.mul S.smooth'.continuous
  have hWs : HasCompactSupport fun x ↦ (W x : ℂ) * v x := S.compact.mul_left
  have hWs' : HasCompactSupport fun x ↦ (W x : ℂ) * v' x := S.compact'.mul_left
  obtain ⟨-, -, hP₂, hPn⟩ := memLp_scalarSpatialFourier_of_continuous hPc hPs
  obtain ⟨hPm', -, -, hPn'⟩ := memLp_scalarSpatialFourier_of_continuous hPc' hPs'
  obtain ⟨-, -, hW₂, hWn⟩ := memLp_scalarSpatialFourier_of_continuous hWc hWs
  obtain ⟨-, -, hW₂', hWn'⟩ := memLp_scalarSpatialFourier_of_continuous hWc' hWs'
  obtain ⟨hQ₂, hQn⟩ := memLp_basicNullDensity hHc hH₀ S.smooth S.compact
  obtain ⟨hq₂, hqn⟩ := memLp_basicNullConvolution hHc hH₀ S.smooth S.compact
  let P := scalarShiftedOperator B g (fun x ↦ r x.1 + W x) c v
  let P' := scalarShiftedOperator B g (fun x ↦ r x.1 + W x) c v'
  let U := fun x ↦ (W x : ℂ) * v x
  let U' := fun x ↦ (W x : ℂ) * v' x
  let Q := basicNullDensity (carrierScale h δ) v
  let C := basicNullCommutatorConstant δ c A * ε
  have hC' : 0 ≤ C := mul_nonneg hC hε
  let D₁ (p : ST) : ℝ := 2 * ‖Fo P p‖
  let D₂ (p : ST) : ℝ := C * (Q p + basicNullConvolution Q p)
  let D₃ (p : ST) : ℝ := ‖Fo U' p‖ + 2 * ‖Fo U p‖
  have h₁ : MemLp D₁ 2 MST := hP₂.norm.const_mul 2
  have h₂ : MemLp D₂ 2 MST := (hQ₂.add hq₂).const_mul C
  have h₃ : MemLp D₃ 2 MST := hW₂'.norm.add (hW₂.norm.const_mul 2)
  have hdom (p : ST) : ‖Fo P' p‖ ≤ D₁ p + D₂ p + D₃ p := by
    obtain ⟨t, ξ⟩ := p
    have hc := S.norm_operator_sub_le hB hγ hg ha hr hW hK haK hA haA t ξ
    have hmb := S.symbol.bound (carrierScale h δ t • ξ)
    have he : Fo P' (t, ξ) = ((Fo P' (t, ξ) - Fo U' (t, ξ)) -
        m (carrierScale h δ t • ξ) * (Fo P (t, ξ) - Fo U (t, ξ))) +
          (m (carrierScale h δ t • ξ) * Fo P (t, ξ) + (Fo U' (t, ξ) - m (carrierScale h δ t • ξ) * Fo U (t, ξ))) := by
      ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    have h₄ : ‖m (carrierScale h δ t • ξ) * Fo P (t, ξ)‖ ≤ D₁ (t, ξ) := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hmb (norm_nonneg _)
    have h₅ : ‖Fo U' (t, ξ) - m (carrierScale h δ t • ξ) * Fo U (t, ξ)‖ ≤ D₃ (t, ξ) := by
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hmb (norm_nonneg _)
    have h₆ := norm_add_le (m (carrierScale h δ t • ξ) * Fo P (t, ξ))
      (Fo U' (t, ξ) - m (carrierScale h δ t • ξ) * Fo U (t, ξ))
    have hc' : _ ≤ D₂ (t, ξ) := hc.trans_eq (by simp only [D₂, C, Q]; ring)
    linarith only [hc', h₄, h₅, h₆]
  have hmain := (basicNull_lpNorm_le hPm'.aestronglyMeasurable ((h₁.add h₂).add h₃) hdom).2
  have hsum : lpNorm (fun p ↦ D₁ p + D₂ p + D₃ p) 2 MST ≤ lpNorm D₁ 2 MST + lpNorm D₂ 2 MST + lpNorm D₃ 2 MST :=
    (lpNorm_add_le (h₁.add h₂) (by norm_num)).trans (add_le_add (lpNorm_add_le h₁ (by norm_num)) le_rfl)
  have hn₁ : lpNorm D₁ 2 MST = 2 * scalarL2Norm P := by
    rw [show D₁ = fun p ↦ 2 * ‖Fo P p‖ from rfl, basicNull_lpNorm_const_mul zero_le_two,
      lpNorm_norm hP₂.aestronglyMeasurable, hPn]
  have hn₂ : lpNorm D₂ 2 MST ≤ C * ((1 + basicNullMass) *
      (adjointBracketNorm v + adjointTruncatedTimeNorm (carrierScale h δ) v)) := by
    rw [show D₂ = fun p ↦ C * (Q p + basicNullConvolution Q p) from rfl,
      basicNull_lpNorm_const_mul hC']
    refine mul_le_mul_of_nonneg_left ((lpNorm_add_le hQ₂ (by norm_num)).trans ((add_le_add hQn hqn).trans_eq ?_)) hC'
    ring
  have hn₃ : lpNorm D₃ 2 MST ≤ 4 * J * scalarL2Norm v := by
    refine (lpNorm_add_le hW₂'.norm (by norm_num)).trans ?_
    rw [basicNull_lpNorm_const_mul zero_le_two, lpNorm_norm hW₂'.aestronglyMeasurable, lpNorm_norm hW₂.aestronglyMeasurable, hWn, hWn']
    have h₄ := scalarL2Norm_mul_le hW hJ S.smooth.continuous S.compact
    have h₅ := (scalarL2Norm_mul_le hW hJ S.smooth'.continuous S.compact').trans
      (mul_le_mul_of_nonneg_left S.scalarL2Norm_le hJ₀)
    linarith only [h₄, h₅]
  rw [← hPn']
  refine hmain.trans (hsum.trans ?_)
  rw [hn₁]
  have : C * ((1 + basicNullMass) * (adjointBracketNorm v + adjointTruncatedTimeNorm (carrierScale h δ) v)) =
    basicNullCommutatorConstant δ c A * (ε * ((1 + basicNullMass) *
      (adjointBracketNorm v + adjointTruncatedTimeNorm (carrierScale h δ) v))) := by
    simp only [C]
    ring
  linarith only [hn₂, hn₃, this]

end BasicNullPair

end NLW

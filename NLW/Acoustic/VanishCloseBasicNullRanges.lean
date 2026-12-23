module

public import NLW.Acoustic.VanishCloseBasicNullTransport

import NLW.Acoustic.VanishCloseRowsEvolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The cut test at high and at low frequencies

Lemma 8.8. At large `H ⟨ξ⟩` the symbol of the cutoff is at least `1/2`, so the gradient and the
transport of the test are controlled by those of its cut. At bounded `H ⟨ξ⟩` the transport of the
cut is small, because the symbol has size `ε H ⟨ξ⟩` there.

* `BasicNullPair.high_gradient_le`, `high_transport_le`: the high frequencies of the test.
* `BasicNullPair.low_transport_le`: the low frequencies of the transport of the cut.
-/

public section

noncomputable section

open Function MeasureTheory Metric Set
open scoped ContDiff

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "Fo" => scalarSpatialFourier
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))

/-- The positive times with `R ≤ H ⟨ξ⟩`. -/
@[expose] def basicNullHighSet (h δ R : ℝ) : Set ST :=
  {p | 0 < p.1 ∧ R ≤ carrierScale h δ p.1 * japaneseBracket p.2}

/-- The points with `H ⟨ξ⟩ ≤ c`, for the bracket of the gradient. -/
@[expose] def basicNullLowSet (h δ c : ℝ) : Set ST :=
  {p | carrierScale h δ p.1 * scalarBracketFrequency p.2 ≤ c}

theorem measurableSet_basicNullHighSet (h δ R : ℝ) : MeasurableSet (basicNullHighSet h δ R) := by
  have h₁ : MeasurableSet {p : ST | 0 < p.1} := measurableSet_lt measurable_const measurable_fst
  have hH : Measurable (carrierScale h δ) := by unfold carrierScale; fun_prop
  have h₂ : Measurable fun p : ST ↦ carrierScale h δ p.1 * japaneseBracket p.2 :=
    (hH.comp measurable_fst).mul (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd)
  exact h₁.inter (measurableSet_le measurable_const h₂)

theorem measurableSet_basicNullLowSet (h δ c : ℝ) : MeasurableSet (basicNullLowSet h δ c) := by
  refine measurableSet_le ?_ measurable_const
  unfold carrierScale scalarBracketFrequency
  fun_prop

namespace BasicNullPair

variable {m : Space → ℂ} {ε h δ : ℝ} {v v' : CT → ℂ} {B : Fin 3 → CT → ℝ} {K : Set Space} {A L R : ℝ}

private theorem half_le (S : BasicNullPair m ε h δ v v') (hR : ∀ x, R ≤ ‖x‖ → 1 / 2 ≤ ‖m x‖) {p : ST}
    (hp : p ∈ basicNullHighSet h δ (R + 1)) : 1 / 2 ≤ ‖m (carrierScale h δ p.1 • p.2)‖ := by
  have hH := S.carrier_pos p.1
  have hH₁ := S.carrier_le_one hp.1
  refine hR _ ?_
  rw [norm_smul, Real.norm_of_nonneg hH.le]
  have hJ : japaneseBracket p.2 ≤ 1 + ‖p.2‖ := by
    rw [japaneseBracket, Real.sqrt_le_left (by positivity)]
    nlinarith only [norm_nonneg p.2]
  have h₁ := mul_le_mul_of_nonneg_left hJ hH.le
  linarith only [hp.2, h₁, hH₁]

/-- The gradient of the test at high frequencies is controlled by that of its cut. -/
theorem high_gradient_le (S : BasicNullPair m ε h δ v v') (hR : ∀ x, R ≤ ‖x‖ → 1 / 2 ≤ ‖m x‖) :
    lpNorm ((basicNullHighSet h δ (R + 1)).indicator fun p : ST ↦ scalarBracketFrequency p.2 • Fo v p) 2 MST ≤
      2 * adjointBracketNorm v' := by
  let f (p : ST) : ℂ := scalarBracketFrequency p.2 • Fo v p
  let f' (p : ST) : ℂ := scalarBracketFrequency p.2 • Fo v' p
  have hf₂ : MemLp f 2 MST := by
    rw [← Measure.volume_eq_prod]
    exact (scalarBracketFrequency_plancherel S.smooth S.compact).1
  have hf₂' : MemLp f' 2 MST := by
    rw [← Measure.volume_eq_prod]
    exact (scalarBracketFrequency_plancherel S.smooth' S.compact').1
  have hn : lpNorm f' 2 MST = adjointBracketNorm v' := (basicNull_scalarL2Norm_eq hf₂'.aestronglyMeasurable).symm
  have hI := hf₂.indicator (measurableSet_basicNullHighSet h δ (R + 1)).nullMeasurableSet
  refine (basicNull_lpNorm_le hI.aestronglyMeasurable (hf₂'.norm.const_mul 2) fun p ↦ ?_).2.trans_eq ?_
  · by_cases hp : p ∈ basicNullHighSet h δ (R + 1)
    · rw [indicator_of_mem hp]
      have hm := S.half_le hR hp
      have hJ := one_le_bracketFrequency p.2
      simp only [f, f']
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (zero_le_one.trans hJ), show Fo v' p = _ from S.fourier p.1 p.2,
        norm_mul]
      have h₁ := mul_le_mul_of_nonneg_right hm (norm_nonneg (Fo v p))
      have h₂ : ‖Fo v p‖ ≤ 2 * (‖m (carrierScale h δ p.1 • p.2)‖ * ‖Fo v (p.1, p.2)‖) := by
        have h₃ : 1 / 2 * ‖Fo v p‖ ≤ ‖m (carrierScale h δ p.1 • p.2)‖ * ‖Fo v (p.1, p.2)‖ := h₁
        linarith only [h₃]
      calc _ ≤ scalarBracketFrequency p.2 * (2 * (‖m (carrierScale h δ p.1 • p.2)‖ * ‖Fo v (p.1, p.2)‖)) :=
            mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans hJ)
        _ = _ := by ring
    · rw [indicator_of_notMem hp, norm_zero]
      positivity
  · rw [basicNull_lpNorm_const_mul zero_le_two, lpNorm_norm hf₂'.aestronglyMeasurable, hn]

private theorem memLp_transport (S : BasicNullPair m ε h δ v v') (hB : BasicNullDrift B K A L) :
    Measurable (Fo (scalarTransport B v')) ∧ MemLp (Fo (scalarTransport B v')) 2 MST ∧
      lpNorm (Fo (scalarTransport B v')) 2 MST = scalarL2Norm (scalarTransport B v') ∧
      Measurable (Fo (scalarTransport B v)) := by
  have ht {u : CT → ℂ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
      Continuous (scalarTransport B u) ∧ HasCompactSupport (scalarTransport B u) := by
    have he : scalarTransport B u = fun x ↦ scalarTimeDeriv u x + ∑ i, (B i x : ℂ) * scalarSpatialDeriv i u x +
        (basicNullDivergence B x : ℂ) * u x := by
      funext x
      rw [scalarTransport_apply (fun i ↦ (hB.smooth i).differentiable (by simp) x) (hu.differentiable (by simp) x)]
      simp only [Complex.real_smul, scalarTimeDeriv, scalarSpatialDeriv, basicNullDivergence, div_eq_inv_mul,
        mul_one]
    have hof {a : CT → ℝ} (ha : Continuous a) : Continuous fun x ↦ (a x : ℂ) := Complex.continuous_ofReal.comp ha
    rw [he]
    constructor
    · exact ((basicNull_smooth_time hu).continuous.add (continuous_finsetSum _ fun i _ ↦
        (hof (hB.smooth i).continuous).mul (basicNull_smooth_spatial hu i).continuous)).add
          ((hof (contDiff_basicNullDivergence hB.smooth).continuous).mul hu.continuous)
    · refine HasCompactSupport.intro (((basicNull_compact_time hc).isCompact.union (isCompact_iUnion fun i ↦
        (basicNull_compact_spatial hc i).isCompact)).union hc.isCompact) fun x hx ↦ ?_
      simp only [mem_union, mem_iUnion, not_or, not_exists] at hx
      rw [image_eq_zero_of_notMem_tsupport hx.1.1, image_eq_zero_of_notMem_tsupport hx.2,
        Finset.sum_eq_zero fun i _ ↦ by rw [image_eq_zero_of_notMem_tsupport (hx.1.2 i), mul_zero]]
      simp
  obtain ⟨h₁, h₂⟩ := ht S.smooth' S.compact'
  obtain ⟨h₃, h₄⟩ := ht S.smooth S.compact
  obtain ⟨hm, -, h₅, h₆⟩ := memLp_scalarSpatialFourier_of_continuous h₁ h₂
  exact ⟨hm, h₅, h₆, (memLp_scalarSpatialFourier_of_continuous h₃ h₄).1⟩

/-- The transport of the test at high frequencies is controlled by the large-shift norm of its cut. -/
theorem high_transport_le (S : BasicNullPair m ε h δ v v') (hB : BasicNullDrift B K A L)
    (hR : ∀ x, R ≤ ‖x‖ → 1 / 2 ≤ ‖m x‖) :
    lpNorm ((basicNullHighSet h δ (R + 1)).indicator (Fo (scalarTransport B v))) 2 MST ≤
      2 * ((1 + 4 * L) * adjointLargeNorm (carrierScale h δ) v') +
        2 * ((8 + δ) * (1 + 12 * A) * (ε * ((1 + basicNullMass) * basicNullEnergy h δ v))) := by
  obtain ⟨-, h₂', hn', hm⟩ := S.memLp_transport hB
  obtain ⟨hE₂, hEn⟩ := S.lpNorm_transport_sub_le hB
  let E (p : ST) : ℂ := Fo (scalarTransport B v') p - m (carrierScale h δ p.1 • p.2) * Fo (scalarTransport B v) p
  have hIm := hm.indicator (measurableSet_basicNullHighSet h δ (R + 1))
  refine (basicNull_lpNorm_le hIm.aestronglyMeasurable ((h₂'.norm.const_mul 2).add (hE₂.norm.const_mul 2))
    fun p ↦ ?_).2.trans ?_
  · by_cases hp : p ∈ basicNullHighSet h δ (R + 1)
    · rw [indicator_of_mem hp]
      have h₁ := mul_le_mul_of_nonneg_right (S.half_le hR hp) (norm_nonneg (Fo (scalarTransport B v) p))
      rw [← norm_mul] at h₁
      have h₂ : ‖m (carrierScale h δ p.1 • p.2) * Fo (scalarTransport B v) p‖ ≤
          ‖Fo (scalarTransport B v') p‖ + ‖E p‖ := by
        have he : m (carrierScale h δ p.1 • p.2) * Fo (scalarTransport B v) p = Fo (scalarTransport B v') p - E p := by
          simp only [E, sub_sub_cancel]
        rw [he]
        exact norm_sub_le _ _
      change _ ≤ 2 * ‖Fo (scalarTransport B v') p‖ + 2 * ‖E p‖
      linarith only [h₁, h₂]
    · rw [indicator_of_notMem hp, norm_zero]
      change 0 ≤ 2 * ‖Fo (scalarTransport B v') p‖ + 2 * ‖E p‖
      positivity
  · refine (lpNorm_add_le (h₂'.norm.const_mul 2) (by norm_num)).trans (add_le_add ?_ ?_)
    · rw [basicNull_lpNorm_const_mul zero_le_two, lpNorm_norm h₂'.aestronglyMeasurable, hn']
      exact mul_le_mul_of_nonneg_left (S.scalarL2Norm_transport_le hB) zero_le_two
    · rw [basicNull_lpNorm_const_mul zero_le_two, lpNorm_norm hE₂.aestronglyMeasurable]
      exact mul_le_mul_of_nonneg_left hEn zero_le_two

/-- The transport of the cut test is small at bounded values of `H ⟨ξ⟩`. -/
theorem low_transport_le (S : BasicNullPair m ε h δ v v') (hB : BasicNullDrift B K A L) {c : ℝ} (hc : 0 ≤ c) :
    lpNorm ((basicNullLowSet h δ c).indicator (Fo (scalarTransport B v'))) 2 MST ≤
      ε * ((1 + c) * ((1 + 4 * L) * basicNullEnergy h δ v) +
        (8 + δ) * (1 + 12 * A) * ((1 + basicNullMass) * basicNullEnergy h δ v)) := by
  have hε := S.const_nonneg
  obtain ⟨hm, -, -, -⟩ := S.memLp_transport hB
  obtain ⟨hE₂, hEn⟩ := S.lpNorm_transport_sub_le hB
  obtain ⟨hT₂, hTn⟩ := S.lpNorm_saturated_transport_le hB
  let E (p : ST) : ℂ := Fo (scalarTransport B v') p - m (carrierScale h δ p.1 • p.2) * Fo (scalarTransport B v) p
  let T (p : ST) : ℂ := min 1 (carrierScale h δ p.1 * scalarBracketFrequency p.2) • Fo (scalarTransport B v) p
  have hC : 0 ≤ ε * (1 + c) := by positivity
  have hIm := hm.indicator (measurableSet_basicNullLowSet h δ c)
  refine (basicNull_lpNorm_le hIm.aestronglyMeasurable ((hT₂.norm.const_mul (ε * (1 + c))).add hE₂.norm)
    fun p ↦ ?_).2.trans ?_
  · change _ ≤ ε * (1 + c) * ‖T p‖ + ‖E p‖
    by_cases hp : p ∈ basicNullLowSet h δ c
    · rw [indicator_of_mem hp]
      have hH := S.carrier_pos p.1
      have hJ := one_le_bracketFrequency p.2
      have h₀ : 0 ≤ min 1 (carrierScale h δ p.1 * scalarBracketFrequency p.2) := by positivity
      have h₁ : ‖m (carrierScale h δ p.1 • p.2)‖ ≤
          ε * (1 + c) * min 1 (carrierScale h δ p.1 * scalarBracketFrequency p.2) := by
        have h₂ := S.symbol.small (carrierScale h δ p.1 • p.2)
        rw [norm_smul, Real.norm_of_nonneg hH.le] at h₂
        refine h₂.trans ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hε
        refine (mul_le_mul_of_nonneg_left (norm_le_bracketFrequency p.2) hH.le).trans ?_
        have hp' : carrierScale h δ p.1 * scalarBracketFrequency p.2 ≤ c := hp
        rcases le_total 1 (carrierScale h δ p.1 * scalarBracketFrequency p.2) with hl | hl
        · rw [min_eq_left hl]
          linarith only [hp']
        · rw [min_eq_right hl]
          exact le_mul_of_one_le_left (by positivity) (by linarith only [hc])
      have he : Fo (scalarTransport B v') p = m (carrierScale h δ p.1 • p.2) * Fo (scalarTransport B v) p + E p := by
        simp only [E, add_sub_cancel]
      rw [he]
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      simp only [T]
      rw [norm_mul, norm_smul, Real.norm_of_nonneg h₀, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)
    · rw [indicator_of_notMem hp, norm_zero]
      positivity
  · refine (lpNorm_add_le (hT₂.norm.const_mul _) (by norm_num)).trans ?_
    rw [basicNull_lpNorm_const_mul hC, lpNorm_norm hT₂.aestronglyMeasurable, lpNorm_norm hE₂.aestronglyMeasurable]
    refine (add_le_add (mul_le_mul_of_nonneg_left hTn hC) hEn).trans_eq ?_
    ring

end BasicNullPair

end NLW

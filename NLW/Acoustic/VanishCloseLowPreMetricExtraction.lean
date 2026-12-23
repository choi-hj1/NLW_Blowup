module

public import NLW.Acoustic.VanishCloseLowPreMetricPairing
public import NLW.Acoustic.VanishCloseGapExtractionFast
public import NLW.Acoustic.VanishCloseSymbolsCompare
public import NLW.Acoustic.VanishCloseSymbolsSupport

import all NLW.Acoustic.VanishCloseLowPreMetric
import all NLW.Acoustic.VanishCloseLowPreMetricSymbol
import all NLW.Acoustic.VanishCloseSymbolsCompare
import all NLW.Scalar.GraphScalarFaceExtraction
import all NLW.Scalar.WeylJointExtraction
import all NLW.Scalar.WeylLpExtraction
import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Extraction with a metric of finite regularity

Lemma 8.11. The magnitude of the low window is measured by the frozen graph metric, which has
finitely many derivatives. The extraction with the fast angle in a smooth comparison metric gives an
extraction in the frozen metric: the measures are the images under the multiplication of both
magnitude slots by the quotient of the two lengths.

* `lowPreCarrierMap`: this map of the carrier.
* `tendsto_lowPre_metric_limit`: the limits of the pairings in the frozen metric.
* `VanishCloseGapFastExtraction.exists_change_metric`: the extraction in the frozen metric.
* `tendsto_vanishCloseLowPre_slow_change_metric`: the slow pairings of the position field.
* `map_lowPreCarrierMap_eq_vanishCloseRescale`: the image measures are those of
  `GraphJoinPlateauComparedFace`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ComplexOrder ContDiff InnerProductSpace Topology

namespace NLW

local notation "Metric₃" => (WeylPhaseAmbient × Space → Space →L[ℝ] Space)
local notation "ST" => ℝ × Space
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

section CarrierMap

/-- The quotient of the lengths of the direction slot in two metrics, where it is positive. -/
@[expose] def lowPreFactor (B Bc : Metric₃) (x : WeylTestAmbient) : ℝ :=
  if 0 < √(⟪x.2.2.1, B (x.1, x.2.1) x.2.2.1⟫_ℝ / ⟪x.2.2.1, Bc (x.1, x.2.1) x.2.2.1⟫_ℝ) then
    √(⟪x.2.2.1, B (x.1, x.2.1) x.2.2.1⟫_ℝ / ⟪x.2.2.1, Bc (x.1, x.2.1) x.2.2.1⟫_ℝ) else 1

theorem lowPreFactor_pos (B Bc : Metric₃) (x : WeylTestAmbient) : 0 < lowPreFactor B Bc x := by
  unfold lowPreFactor
  split_ifs with h
  exacts [h, one_pos]

private theorem lowPre_scaleMul_mem {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hr : 0 < r) :
    compactScaleMul s r ∈ Icc (0 : ℝ) 1 := by
  have hd := compactScaleMul_pos_denominator hs hr
  exact ⟨div_nonneg (mul_nonneg hs.1 hr.le) hd.le, (div_le_one hd).2 (by linarith only [hs.2])⟩

variable {outer : ℝ}

private theorem lowPre_carrier_mem (x : Carrier outer) :
    x.val ∈ weylPhaseTorus ×ˢ (closedBall (0 : Space) (outer + 1) ×ˢ
      (closedBall (0 : Space) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) := x.property

/-- Multiplication of the two magnitude slots of the carrier by the quotient of the lengths. -/
@[expose] def lowPreCarrierMap (B Bc : Metric₃) (x : Carrier outer) : Carrier outer :=
  ⟨(x.val.1, x.val.2.1, x.val.2.2.1, compactScaleMul x.val.2.2.2.1 (lowPreFactor B Bc x.val),
      compactScaleMul x.val.2.2.2.2 (lowPreFactor B Bc x.val)), by
    have h : x.val ∈ weylPhaseTorus ×ˢ (closedBall (0 : Space) (outer + 1) ×ˢ
      (closedBall (0 : Space) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) := x.property
    have hf := lowPreFactor_pos B Bc x.val
    exact ⟨h.1, h.2.1, h.2.2.1, lowPre_scaleMul_mem h.2.2.2.1 hf,
      lowPre_scaleMul_mem h.2.2.2.2 hf⟩⟩

theorem lowPreCarrierMap_direction (B Bc : Metric₃) (x : Carrier outer) :
    (lowPreCarrierMap B Bc x).val.2.2.1 = x.val.2.2.1 := rfl

theorem lowPreCarrierMap_position (B Bc : Metric₃) (x : Carrier outer) :
    (lowPreCarrierMap B Bc x).val.2.1 = x.val.2.1 := rfl

/-- The two faces are preserved. -/
theorem lowPreCarrierMap_faces (B Bc : Metric₃) {x : Carrier outer}
    (hx : x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1) :
    (lowPreCarrierMap B Bc x).val.2.2.2.2 = 0 ∨ (lowPreCarrierMap B Bc x).val.2.2.2.1 = 1 := by
  have hf := lowPreFactor_pos B Bc x.val
  rcases hx with h | h
  · left
    change compactScaleMul x.val.2.2.2.2 _ = 0
    rw [h, compactScaleMul, zero_mul, zero_div]
  · right
    change compactScaleMul x.val.2.2.2.1 _ = 1
    rw [h, compactScaleMul, one_mul, sub_self, zero_add, div_self hf.ne']

theorem measurable_lowPreCarrierMap {B Bc : Metric₃} (hB : Continuous B) (hBc : Continuous Bc) :
    Measurable (lowPreCarrierMap (outer := outer) B Bc) := by
  have hd : Continuous fun x : WeylTestAmbient ↦ x.2.2.1 := continuous_snd.snd.fst
  have hp : Continuous fun x : WeylTestAmbient ↦ (x.1, x.2.1) :=
    continuous_fst.prodMk continuous_snd.fst
  have hq {M : Metric₃} (hM : Continuous M) :
      Continuous fun x : WeylTestAmbient ↦ ⟪x.2.2.1, M (x.1, x.2.1) x.2.2.1⟫_ℝ :=
    hd.inner ((hM.comp hp).clm_apply hd)
  have hr : Measurable fun x : WeylTestAmbient ↦
      √(⟪x.2.2.1, B (x.1, x.2.1) x.2.2.1⟫_ℝ / ⟪x.2.2.1, Bc (x.1, x.2.1) x.2.2.1⟫_ℝ) :=
    Real.continuous_sqrt.measurable.comp ((hq hB).measurable.div (hq hBc).measurable)
  have hf : Measurable (lowPreFactor B Bc) :=
    Measurable.ite (measurableSet_lt measurable_const hr) hr measurable_const
  have hm {s : WeylTestAmbient → ℝ} (hs : Measurable s) :
      Measurable fun x ↦ compactScaleMul (s x) (lowPreFactor B Bc x) :=
    (hs.mul hf).div ((measurable_const.sub hs).add (hs.mul hf))
  have hu : Measurable fun x : WeylTestAmbient ↦ x.2.2.2.1 := continuous_snd.snd.snd.fst.measurable
  have hl : Measurable fun x : WeylTestAmbient ↦ x.2.2.2.2 := continuous_snd.snd.snd.snd.measurable
  refine Measurable.subtype_mk ?_
  exact (measurable_fst.prodMk (continuous_snd.fst.measurable.prodMk
    (hd.measurable.prodMk ((hm hu).prodMk (hm hl))))).comp measurable_subtypeVal

private theorem lowPre_form_pos {M : Metric₃} {c : ℝ} (hc : 0 < c)
    (hM : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, M (p, y) v⟫_ℝ) (x : Carrier outer)
    (hx : ‖x.val.2.2.1‖ = 1) : 0 < ⟪x.val.2.2.1, M (x.val.1, x.val.2.1) x.val.2.2.1⟫_ℝ := by
  have h := hM x.val.1 (lowPre_carrier_mem x).1 x.val.2.1 x.val.2.2.1
  rw [hx, one_pow, mul_one] at h
  exact hc.trans_le h

/-- Over unit directions the map is the rescaling used for the tests. -/
theorem lowPreCarrierMap_val {B Bc : Metric₃} (x : Carrier outer)
    (hB : 0 < ⟪x.val.2.2.1, B (x.val.1, x.val.2.1) x.val.2.2.1⟫_ℝ)
    (hBc : 0 < ⟪x.val.2.2.1, Bc (x.val.1, x.val.2.1) x.val.2.2.1⟫_ℝ) :
    (lowPreCarrierMap B Bc x).val = lowPreRescale B Bc x.val := by
  have hf : lowPreFactor B Bc x.val = √(⟪x.val.2.2.1, B (x.val.1, x.val.2.1) x.val.2.2.1⟫_ℝ /
      ⟪x.val.2.2.1, Bc (x.val.1, x.val.2.1) x.val.2.2.1⟫_ℝ) :=
    ite_eq_left (Real.sqrt_pos.2 (div_pos hB hBc))
  simp only [lowPreCarrierMap, hf, lowPreRescale, lowPreMagnitude, lowPreLength, zero_add,
    Real.sqrt_one, one_mul]

/-- The rescaled carrier points depend continuously on the value of the metric. -/
private theorem tendsto_lowPreRescale {B Bc : Metric₃} {B' : ℕ → Metric₃} (x : Carrier outer)
    (hB : 0 < ⟪x.val.2.2.1, B (x.val.1, x.val.2.1) x.val.2.2.1⟫_ℝ)
    (hBc : 0 < ⟪x.val.2.2.1, Bc (x.val.1, x.val.2.1) x.val.2.2.1⟫_ℝ)
    (h : Tendsto (fun i ↦ B' i (x.val.1, x.val.2.1)) atTop (𝓝 (B (x.val.1, x.val.2.1)))) :
    Tendsto (fun i ↦ lowPreRescale (B' i) Bc x.val) atTop (𝓝 (lowPreRescale B Bc x.val)) := by
  have hc := lowPre_carrier_mem x
  have hform : Tendsto (fun i ↦ ⟪x.val.2.2.1, B' i (x.val.1, x.val.2.1) x.val.2.2.1⟫_ℝ) atTop
      (𝓝 ⟪x.val.2.2.1, B (x.val.1, x.val.2.1) x.val.2.2.1⟫_ℝ) :=
    tendsto_const_nhds.inner
      (((ContinuousLinearMap.apply ℝ Space x.val.2.2.1).continuous.tendsto _).comp h)
  have hr : Tendsto (fun i ↦ √((0 : ℝ) + 1) *
      √(⟪x.val.2.2.1, B' i (x.val.1, x.val.2.1) x.val.2.2.1⟫_ℝ /
        ⟪x.val.2.2.1, Bc (x.val.1, x.val.2.1) x.val.2.2.1⟫_ℝ)) atTop
      (𝓝 (√((0 : ℝ) + 1) * √(⟪x.val.2.2.1, B (x.val.1, x.val.2.1) x.val.2.2.1⟫_ℝ /
        ⟪x.val.2.2.1, Bc (x.val.1, x.val.2.1) x.val.2.2.1⟫_ℝ))) :=
    ((Real.continuous_sqrt.tendsto _).comp (hform.div_const _)).const_mul _
  have hpos : 0 < √((0 : ℝ) + 1) * √(⟪x.val.2.2.1, B (x.val.1, x.val.2.1) x.val.2.2.1⟫_ℝ /
      ⟪x.val.2.2.1, Bc (x.val.1, x.val.2.1) x.val.2.2.1⟫_ℝ) :=
    mul_pos (Real.sqrt_pos.2 (by norm_num)) (Real.sqrt_pos.2 (div_pos hB hBc))
  have hs {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :=
    (hr.const_mul s).div ((hr.const_mul s).const_add (1 - s))
      (compactScaleMul_pos_denominator hs hpos).ne'
  exact tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
    (tendsto_const_nhds.prodMk_nhds ((hs hc.2.2.2.1).prodMk_nhds (hs hc.2.2.2.2))))

end CarrierMap

section Limit

variable {outer : ℝ} {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]

/-- Lemma 8.11: if the pairings with a fast angle in a smooth comparison metric converge to a
measure over unit directions, then the pairings in a metric with eight derivatives converge to its
image under the multiplication of the magnitude slots by the quotient of the lengths. -/
theorem tendsto_lowPre_metric_limit {B Bc : Metric₃} {B₀ : Space →L[ℝ] Space} {R c c' : ℝ}
    (hc : 0 < c) (hc' : 0 < c') (hB : ContDiff ℝ 8 B) (hExt : ∀ p y, R ≤ ‖y‖ → B (p, y) = B₀)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hBc : ContDiff ℝ ∞ Bc)
    (hEllc : ∀ p ∈ weylPhaseTorus, ∀ y v, c' * ‖v‖ ^ 2 ≤ ⟪v, Bc (p, y) v⟫_ℝ)
    {χ ρ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχr : tsupport χ ⊆ closedBall (0 : Space) (outer + 1))
    (hρm : Measurable ρ) (hρ : ∀ ξ, |ρ ξ| ≤ 1) {θ : ℕ → T → Circle} {p : ℕ → T → WeylPhaseAmbient}
    {H N : ℕ → T → ℝ} {u : ℕ → T × Space → ℂ} (hθ : ∀ n, Measurable (θ n))
    (hp : ∀ n, Measurable (p n)) (hpT : ∀ n t, p n t ∈ weylPhaseTorus)
    (hHm : ∀ n, Measurable (H n)) (hH : ∀ n t, 0 ≤ H n t) (hNm : ∀ n, Measurable (N n))
    (hN : ∀ n t, 0 < N n t) (hu : ∀ n, Measurable (u n))
    (hfree : free_of_bounded_frequencies (τ.prod volume) u)
    {ν : Measure (Circle × Carrier outer)} [IsFiniteMeasure ν]
    (hdir : ∀ᵐ z ∂ν, ‖z.2.val.2.2.1‖ = 1)
    (hlim : ∀ q : FastWeylTestAmbient → ℝ, Continuous q → (∀ z, ContDiff ℝ ∞ fun x ↦ q (z, x)) →
      (∀ k ≤ 8, Continuous fun w : FastWeylTestAmbient ↦
        iteratedFDeriv ℝ k (fun x ↦ q (w.1, x)) w.2) →
      Tendsto (fun n ↦ evaluatedFastWeylPairing τ Bc χ ρ q (θ n) (p n) (H n) (N n) (u n)) atTop
        (𝓝 (∫ z : Circle × Carrier outer, q (z.1, z.2) ∂ν)))
    {q : FastWeylTestAmbient → ℝ} (hqc : Continuous q) (hq : ∀ z, ContDiff ℝ ∞ fun x ↦ q (z, x))
    (hjet : ∀ k ≤ 8, Continuous fun w : FastWeylTestAmbient ↦
      iteratedFDeriv ℝ k (fun x ↦ q (w.1, x)) w.2) :
    Tendsto (fun n ↦ evaluatedFastWeylPairing τ B χ ρ q (θ n) (p n) (H n) (N n) (u n)) atTop
      (𝓝 (∫ z : Circle × Carrier outer, q (z.1, lowPreCarrierMap B Bc z.2) ∂ν)) := by
  obtain ⟨B', hB', hEll', _, happ⟩ := exists_smooth_torus_metric_approximation hc hB hEll hExt
  let m := min (c / 2) c'
  have hm : 0 < m := lt_min (half_pos hc) hc'
  have hweak {M : Metric₃} {d : ℝ} (hd : m ≤ d)
      (h : ∀ p ∈ weylPhaseTorus, ∀ y v, d * ‖v‖ ^ 2 ≤ ⟪v, M (p, y) v⟫_ℝ) :
      ∀ p ∈ weylPhaseTorus, ∀ y v, m * ‖v‖ ^ 2 ≤ ⟪v, M (p, y) v⟫_ℝ := fun p hp y v ↦
    (mul_le_mul_of_nonneg_right hd (sq_nonneg _)).trans (h p hp y v)
  have hE := hweak ((min_le_left _ _).trans (half_le_self hc.le)) hEll
  have hEc := hweak (min_le_right _ _) hEllc
  have hE' (i : ℕ) := hweak (min_le_left _ _) (hEll' i)
  have hclose : ∀ j ≤ 8, ∀ ε > 0, ∀ᶠ i in atTop, ∀ p ∈ weylPhaseTorus,
      ∀ y ∈ closedBall (0 : Space) (outer + 1), ‖iteratedFDeriv ℝ j (fun x ↦ B' i (p, x)) y -
        iteratedFDeriv ℝ j (fun x ↦ B (p, x)) y‖ ≤ ε := by
    intro j hj ε hε
    filter_upwards [happ _ (isCompact_weylPhaseTorus.prod
      (isCompact_closedBall (0 : Space) (outer + 1))) j hj ε hε] with i hi p hp y hy
    have hd : ContDiff ℝ j (B' i - B) :=
      ((hB' i).of_le (by simp)).sub (hB.of_le (by exact_mod_cast hj))
    have hf : ContDiff ℝ j (fun x ↦ B' i (p, x)) :=
      ((hB' i).of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
    have hg : ContDiff ℝ j (fun x ↦ B (p, x)) :=
      (hB.of_le (by exact_mod_cast hj)).comp (contDiff_const.prodMk contDiff_id)
    rw [← iteratedFDeriv_sub_apply hf.contDiffAt hg.contDiffAt]
    refine (norm_iteratedFDeriv_spatial_restriction_le (p := p) (y := y) hd).trans ?_
    rw [iteratedFDeriv_sub_apply ((hB' i).contDiffAt.of_le (by simp))
      ((hB.of_le (by exact_mod_cast hj)).contDiffAt)]
    exact hi _ ⟨hp, hy⟩
  choose Ψ hΨ hΨe using fun i ↦ exists_lowPre_rescaled_test hm (hB' i) hBc (hE' i) hEc (outer + 1)
  have hval : ∀ᵐ z ∂ν, ∀ i, Ψ i z.2 = (lowPreCarrierMap (B' i) Bc z.2).val := by
    filter_upwards [hdir] with z hz i
    have h := lowPre_carrier_mem z.2
    rw [lowPreCarrierMap_val _ (lowPre_form_pos hm (hE' i) _ hz) (lowPre_form_pos hm hEc _ hz)]
    exact (hΨe i z.2 h.1 h.2.1 hz h.2.2.2).eq_of_nhds
  have hcar : Continuous fun z : Circle × Carrier outer ↦ q (z.1, z.2) :=
    hqc.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  let instLowPreMetricExtractionCompact : CompactSpace (Carrier outer) :=
    isCompact_iff_compactSpace.1 (isCompact_weylPhaseTorus.prod ((isCompact_closedBall _ _).prod
      ((isCompact_closedBall _ _).prod (isCompact_Icc.prod isCompact_Icc))))
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcar.continuousOn
  have hl : Tendsto (fun i ↦ ∫ z : Circle × Carrier outer, q (z.1, Ψ i z.2) ∂ν) atTop
      (𝓝 (∫ z : Circle × Carrier outer, q (z.1, lowPreCarrierMap B Bc z.2) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C) (fun i ↦ ?_) (integrable_const _)
      (fun i ↦ ?_) ?_
    · exact (hqc.comp (continuous_fst.prodMk ((hΨ i).continuous.comp
        (continuous_subtypeVal.comp continuous_snd)))).aestronglyMeasurable
    · filter_upwards [hval] with z hz
      rw [hz i]
      exact hC (z.1, lowPreCarrierMap (B' i) Bc z.2) (mem_univ _)
    · filter_upwards [hval, hdir] with z hz hz₁
      have h := lowPre_carrier_mem z.2
      have h₀ : Tendsto (fun i ↦ B' i (z.2.val.1, z.2.val.2.1)) atTop
          (𝓝 (B (z.2.val.1, z.2.val.2.1))) := by
        refine tendsto_iff_norm_sub_tendsto_zero.2 (Metric.tendsto_nhds.2 fun ε hε ↦ ?_)
        filter_upwards [hclose 0 (by norm_num) (ε / 2) (half_pos hε)] with i hi
        have hi := hi _ h.1 _ h.2.1
        have he : iteratedFDeriv ℝ 0 (fun x ↦ B' i (z.2.val.1, x)) z.2.val.2.1 -
            iteratedFDeriv ℝ 0 (fun x ↦ B (z.2.val.1, x)) z.2.val.2.1 =
            iteratedFDeriv ℝ 0 (fun x ↦ B' i (z.2.val.1, x) - B (z.2.val.1, x)) z.2.val.2.1 := by
          ext v
          simp only [sub_apply, iteratedFDeriv_zero_apply]
        rw [he, norm_iteratedFDeriv_zero] at hi
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
        exact hi.trans_lt (half_lt_self hε)
      have hf := lowPre_form_pos hm hE z.2 hz₁
      have hfc := lowPre_form_pos hm hEc z.2 hz₁
      rw [lowPreCarrierMap_val _ hf hfc]
      refine ((hqc.tendsto _).comp (tendsto_const_nhds.prodMk_nhds
        (tendsto_lowPreRescale z.2 hf hfc h₀))).congr fun i ↦ ?_
      rw [hz i, lowPreCarrierMap_val _ (lowPre_form_pos hm (hE' i) _ hz₁) hfc]
      rfl
  exact tendsto_lowPre_change_metric hm hB (hBc.of_le (by simp)) (fun i ↦ (hB' i).of_le (by simp))
    hE hEc hE' hclose hΨ hΨe hqc hq hjet hχ hχr hρm hρ hθ hp hpT hHm hH hNm hN hu hfree
    (fun i ↦ hlim _ (hqc.comp (continuous_fst.prodMk ((hΨ i).continuous.comp continuous_snd)))
      (fun z ↦ (hq z).comp (hΨ i)) fun j hj ↦ continuous_lowPre_family_jet_comp
        (fun s ↦ (hq s).of_le (by simp)) ((hΨ i).of_le (by simp)) hjet hj) hl

end Limit

section Extraction

variable {outer : ℝ} {ho : 0 < outer} {B Bc : Metric₃} {B₀ : Space →L[ℝ] Space} {R c c' : ℝ}
  {phase : ℕ → ℝ → WeylPhaseAmbient} {H : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → Circle}

private theorem lowPre_cutoff_facts (ho : 0 < outer) :
    ContDiff ℝ ∞ (graphSourceCutoff ho (lt_add_one outer)) ∧
      tsupport (graphSourceCutoff ho (lt_add_one outer)) ⊆ closedBall (0 : Space) (outer + 1) ∧
      Measurable (fun x : Space ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) ∧
      ∀ x : Space, |1 - graphSourceCutoff zero_lt_one one_lt_two x| ≤ 1 := by
  obtain ⟨h₁, _, h₂, _, _⟩ := graph_source_cutoff_spec ho (lt_add_one outer)
  obtain ⟨h₃, _, _, h₄, _⟩ := graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two
  refine ⟨h₁, h₂.trans ball_subset_closedBall, (contDiff_const.sub h₃).continuous.measurable,
    fun x ↦ ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr (h₄ x).2)]
  exact sub_le_self 1 (h₄ x).1

private theorem lowPre_polarization_facts {Z Y : ℕ → ST → ℂ} (hZm : ∀ n, Measurable (Z n))
    (hYm : ∀ n, Measurable (Y n)) (hZ : free_of_bounded_frequencies MST Z)
    (hY : free_of_bounded_frequencies MST Y) (j : Fin 4) :
    (∀ n, Measurable (weylLpPolarization (Z n) (Y n) j)) ∧
      free_of_bounded_frequencies MST fun n ↦ weylLpPolarization (Z n) (Y n) j := by
  refine ⟨fun n ↦ ?_, ?_⟩
  · fin_cases j
    · exact hZm n
    · exact hYm n
    · exact (hZm n).add (hYm n)
    · exact (hZm n).add ((hYm n).const_smul (-Complex.I))
  · fin_cases j
    · exact hZ
    · exact hY
    · simpa only [weylLpPolarization, Matrix.cons_val_succ', Matrix.cons_val_zero', one_smul]
        using free_frequency_linear_combination hZ hY 1 1
    · simpa only [weylLpPolarization, Matrix.cons_val_succ', Matrix.cons_val_zero', one_smul]
        using free_frequency_linear_combination hZ hY 1 (-Complex.I)

private theorem weylMatrixMeasure_lowPre_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Fin 4 → Measure X) {f : X → Y} (hf : Measurable f) {s : Set Y} (hs : MeasurableSet s) :
    weylMatrixMeasure (fun j ↦ (ν j).map f) s = weylMatrixMeasure ν (f ⁻¹' s) := by
  unfold weylMatrixMeasure
  congr 1
  funext j
  rw [measureReal_def, measureReal_def, Measure.map_apply hf hs]

/-- Lemma 8.11: an extraction with the fast angle in a smooth comparison metric gives one in the
frozen metric, along the same subsequence. -/
theorem VanishCloseGapFastExtraction.exists_change_metric {Z Y : ℕ → ST → ℂ}
    {μ : Fin 4 → Measure (Carrier outer)}
    (F : VanishCloseGapFastExtraction ho Bc phase H θ Z Y μ)
    (hdir : ∀ j, ∀ᵐ x ∂μ j, ‖x.val.2.2.1‖ = 1)
    (hc : 0 < c) (hc' : 0 < c') (hB : ContDiff ℝ 8 B) (hExt : ∀ p y, R ≤ ‖y‖ → B (p, y) = B₀)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hBc : ContDiff ℝ ∞ Bc)
    (hEllc : ∀ p ∈ weylPhaseTorus, ∀ y v, c' * ‖v‖ ^ 2 ≤ ⟪v, Bc (p, y) v⟫_ℝ)
    (hp : ∀ n, Measurable (phase n)) (hpA : ∀ n a, phase n a ∈ weylPhaseTorus)
    (hHm : ∀ n, Measurable (H n)) (hH : ∀ n a, 0 ≤ H n a) (hθ : ∀ n, Measurable (θ n))
    (hZm : ∀ n, Measurable (Z n)) (hYm : ∀ n, Measurable (Y n))
    (hZ : free_of_bounded_frequencies MST Z) (hY : free_of_bounded_frequencies MST Y) :
    ∃ F' : VanishCloseGapFastExtraction ho B phase H θ Z Y
        (fun j ↦ (μ j).map (lowPreCarrierMap B Bc)),
      F'.τ = F.τ ∧ ∀ j, F'.ν j = (F.ν j).map (Prod.map id (lowPreCarrierMap B Bc)) := by
  have hT : Measurable (lowPreCarrierMap (outer := outer) B Bc) :=
    measurable_lowPreCarrierMap hB.continuous hBc.continuous
  have hf : Measurable (Prod.map (id : Circle → Circle) (lowPreCarrierMap (outer := outer) B Bc)) :=
    measurable_id.prodMap hT
  have hfin := F.isFiniteMeasure
  obtain ⟨hχs, hχr, hρm, hρb⟩ := lowPre_cutoff_facts ho
  have hdir' (j : Fin 4) : ∀ᵐ z ∂F.ν j, ‖z.2.val.2.2.1‖ = 1 := by
    have h := hdir j
    rw [← F.map_snd j] at h
    exact ae_of_ae_map measurable_snd.aemeasurable h
  refine ⟨⟨F.τ, fun j ↦ (F.ν j).map (Prod.map id (lowPreCarrierMap B Bc)), F.strictMono,
    fun j ↦ Measure.isFiniteMeasure_map _ _, fun s hs ↦ ?_, fun j ↦ ?_, fun j q hqc hq hjet ↦ ?_⟩,
    rfl, fun _ ↦ rfl⟩
  · rw [weylMatrixMeasure_lowPre_map F.ν hf hs]
    exact F.posSemidef _ (hf hs)
  · rw [Measure.map_map measurable_snd hf, ← F.map_snd j, Measure.map_map hT measurable_snd]
    rfl
  · have hU := lowPre_polarization_facts (fun n ↦ hZm (F.τ n)) (fun n ↦ hYm (F.τ n))
      (free_of_bounded_frequencies_comp hZ F.strictMono.tendsto_atTop)
      (free_of_bounded_frequencies_comp hY F.strictMono.tendsto_atTop) j
    have hcar : Continuous fun z : Circle × Carrier outer ↦ q (z.1, z.2) :=
      hqc.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
    rw [integral_map hf.aemeasurable hcar.aestronglyMeasurable]
    exact tendsto_lowPre_metric_limit hc hc' hB hExt hEll hBc hEllc hχs hχr hρm hρb
      (fun n ↦ hθ (F.τ n)) (fun n ↦ hp (F.τ n)) (fun n ↦ hpA (F.τ n)) (fun n ↦ hHm (F.τ n))
      (fun n ↦ hH (F.τ n)) (fun n ↦ measurable_const.max ((measurable_const.div (hHm (F.τ n))).log))
      (fun n a ↦ zero_lt_one.trans_le (le_max_left _ _)) hU.1 hU.2 (hdir' j)
      (fun q h₁ h₂ h₃ ↦ F.tendsto_pairing j q h₁ h₂ h₃) hqc hq hjet

/-- Lemma 8.11: the slow pairings of one field in the frozen metric converge to the image of its
measure in the comparison metric. -/
theorem tendsto_vanishCloseLowPre_slow_change_metric {X : ℕ → ST → ℂ}
    {position : Measure (Carrier outer)} [IsFiniteMeasure position]
    (hdir : ∀ᵐ x ∂position, ‖x.val.2.2.1‖ = 1)
    (hc : 0 < c) (hc' : 0 < c') (hB : ContDiff ℝ 8 B) (hExt : ∀ p y, R ≤ ‖y‖ → B (p, y) = B₀)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hBc : ContDiff ℝ ∞ Bc)
    (hEllc : ∀ p ∈ weylPhaseTorus, ∀ y v, c' * ‖v‖ ^ 2 ≤ ⟪v, Bc (p, y) v⟫_ℝ)
    (hp : ∀ n, Measurable (phase n)) (hpA : ∀ n a, phase n a ∈ weylPhaseTorus)
    (hHm : ∀ n, Measurable (H n)) (hH : ∀ n a, 0 ≤ H n a)
    (hXm : ∀ n, Measurable (X n)) (hX : free_of_bounded_frequencies MST X)
    (hpos : ∀ q : WeylTestAmbient → ℝ, ContDiff ℝ ∞ q →
      Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) Bc
        (graphSourceCutoff ho (lt_add_one outer))
        (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) q (phase n) (H n)
        (fun a ↦ max 1 (Real.log (1 / H n a))) (X n)) atTop
          (𝓝 (∫ x : Carrier outer, q x ∂position)))
    {q : WeylTestAmbient → ℝ} (hq : ContDiff ℝ ∞ q) :
    Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) B
      (graphSourceCutoff ho (lt_add_one outer))
      (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) q (phase n) (H n)
      (fun a ↦ max 1 (Real.log (1 / H n a))) (X n)) atTop
        (𝓝 (∫ x : Carrier outer, q x ∂position.map (lowPreCarrierMap B Bc))) := by
  have hT : Measurable (lowPreCarrierMap (outer := outer) B Bc) :=
    measurable_lowPreCarrierMap hB.continuous hBc.continuous
  obtain ⟨hχs, hχr, hρm, hρb⟩ := lowPre_cutoff_facts ho
  let i : (Carrier outer) → Circle × Carrier outer := fun x ↦ (1, x)
  have hi : Measurable i := measurable_const.prodMk measurable_id
  let ν := position.map i
  have hν : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  have hdir' : ∀ᵐ z ∂ν, ‖z.2.val.2.2.1‖ = 1 := by
    refine (ae_map_iff hi.aemeasurable (measurableSet_eq_fun ?_ measurable_const)).2 hdir
    exact ((continuous_snd.snd.fst.comp continuous_subtypeVal).comp continuous_snd).norm.measurable
  have h := tendsto_lowPre_metric_limit (τ := (volume : Measure ℝ)) (θ := fun _ _ ↦ (1 : Circle))
    (N := fun n a ↦ max 1 (Real.log (1 / H n a))) (ν := ν) (q := fun w ↦ q w.2)
    hc hc' hB hExt hEll hBc hEllc hχs hχr hρm hρb (fun n ↦ measurable_const) hp hpA hHm hH
    (fun n ↦ measurable_const.max ((measurable_const.div (hHm n)).log))
    (fun n a ↦ zero_lt_one.trans_le (le_max_left _ _)) hXm hX hdir' (fun g h₁ h₂ _ ↦ by
      have hcar : Continuous fun z : Circle × Carrier outer ↦ g (z.1, z.2) :=
        h₁.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
      rw [integral_map hi.aemeasurable hcar.aestronglyMeasurable]
      exact hpos (fun x ↦ g (1, x)) (h₂ 1)) (hq.continuous.comp continuous_snd) (fun _ ↦ hq)
      fun k _ ↦ (hq.continuous_iteratedFDeriv (by simp)).comp continuous_snd
  have hqT : Measurable fun x : Carrier outer ↦ q (lowPreCarrierMap B Bc x) :=
    hq.continuous.measurable.comp (measurable_subtypeVal.comp hT)
  have hqc : Continuous fun x : Carrier outer ↦ q x := hq.continuous.comp continuous_subtypeVal
  rw [integral_map hT.aemeasurable hqc.aestronglyMeasurable]
  have he : (∫ z : Circle × Carrier outer, q (lowPreCarrierMap B Bc z.2) ∂ν) =
      ∫ x : Carrier outer, q (lowPreCarrierMap B Bc x) ∂position := by
    have hm : Measurable fun z : Circle × Carrier outer ↦ q (lowPreCarrierMap B Bc z.2) :=
      hqT.comp measurable_snd
    exact integral_map hi.aemeasurable hm.aestronglyMeasurable
  rw [← he]
  exact h

/-- The image measures are those of `GraphJoinPlateauComparedFace` when the metric agrees with the
limiting metric on the ball of the tests. -/
theorem map_lowPreCarrierMap_eq_vanishCloseRescale (L : GraphJoinPlateauLimitSymbols (outer + 1))
    (hc' : 0 < c')
    (hEllc : ∀ p ∈ weylPhaseTorus, ∀ y v, c' * ‖v‖ ^ 2 ≤ ⟪v, Bc (p, y) v⟫_ℝ)
    (hL : ∀ p ∈ weylPhaseTorus, ∀ y ∈ closedBall (0 : Space) (outer + 1),
      B (p, y) = L.b (L.p₀, graphJoinChartPhase p, y))
    {μ : Measure (Carrier outer)} (hdir : ∀ᵐ x ∂μ, ‖x.val.2.2.1‖ = 1) :
    μ.map (lowPreCarrierMap B Bc) = μ.map (vanishCloseRescale L Bc) := by
  refine Measure.map_congr ?_
  filter_upwards [hdir] with x hx
  have hmem := lowPre_carrier_mem x
  have h₁ := L.metric_pos _ (vanishClose_chartPhase_mem x) _ hmem.2.1 _
    (mem_sphere_zero_iff_norm.mpr hx)
  have h₂ := lowPre_form_pos hc' hEllc x hx
  have he : lowPreFactor B Bc x.val = vanishCloseFactor L Bc x.val := by
    rw [vanishCloseFactor_eq L Bc hc' hEllc x hx, lowPreFactor, hL _ hmem.1 _ hmem.2.1,
      real_inner_comm, real_inner_comm (Bc (x.val.1, x.val.2.1) x.val.2.2.1),
      ite_eq_left (Real.sqrt_pos.2 (div_pos h₁ (by rwa [real_inner_comm])))]
  apply Subtype.ext
  simp only [lowPreCarrierMap, vanishCloseRescale, he]

end Extraction

end NLW

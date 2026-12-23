module

public import NLW.Acoustic.JoinedLinearLineSmooth
import all NLW.Acoustic.JoinedLinearLineAverage
import all NLW.Acoustic.JoinedLinearLineParts
import all NLW.Acoustic.JoinedLinearLineSmooth
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Convergence of the smooth approximations of the sources

Proposition 5.3(ii). The dilated averages of a source on the torus times the unit ball converge
weakly in `L²` to the source when the kernels concentrate and the dilation tends to the identity.
With the norm bound of `JoinedLinearLineSmooth` this gives, for every source with `k` weak
derivatives in the four physical directions, a sequence of smooth periodic functions which converges
weakly to it with bounded directional norms.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Circle₂" => AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)
local notation "τB" => Measure.prod (volume : Measure Circle₂)
  (Measure.restrict (volume : Measure Space) (Metric.ball 0 1))

local instance joinedLinearLineLimit_factPos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

attribute [local instance] timeLineOutwardExtMeasure_secondCountable
  joinedLinearLineParts_circle_isAddHaar joinedLinearLineAverage_isAddHaar₀
  joinedLinearLineAverage_isAddHaar

variable {k : ℕ} {q : JoinedParams}

section Limit

variable {u : Circle₂ × Space → ℝ}

/-- The pairing with a continuous function with compact support after the dilation. -/
private theorem integral_dilate_continuous {t : ℝ} (ht : 0 < t) (hu : Measurable u)
    {f : Circle₂ × Space → ℝ} (hf : Continuous f) (a : Circle₂ × Space) :
    ∫ p, u (lineDilate t p) * f (p + a) ∂lineTorusVolume =
      (t ^ 3)⁻¹ * ∫ p, u p * f (lineDilate t⁻¹ p + a) ∂lineTorusVolume := by
  let F : Circle₂ × Space → ℝ := fun p => u p * f (lineDilate t⁻¹ p + a)
  have hF : Measurable F :=
    hu.mul (hf.comp ((continuous_lineDilate t⁻¹).add continuous_const)).measurable
  have h₁ : ∫ p, u (lineDilate t p) * f (p + a) ∂lineTorusVolume =
      ∫ p, F (lineDilate t p) ∂lineTorusVolume := by
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    change _ = u (lineDilate t p) * f (lineDilate t⁻¹ (lineDilate t p) + a)
    have h : lineDilate t⁻¹ (lineDilate t p) = p := Prod.ext rfl (inv_smul_smul₀ ht.ne' _)
    rw [h]
  rw [h₁, ← integral_map (continuous_lineDilate t).measurable.aemeasurable
    hF.aestronglyMeasurable, map_lineDilate ht, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.2 (pow_nonneg ht.le 3)), smul_eq_mul]

/-- Convergence of the pairings of the dilated averages with a continuous function with compact
support. -/
private theorem tendsto_mollify_continuous {K : ℕ → Cell → ℝ} {r t : ℕ → ℝ}
    (hK : ∀ n, LineKernel (K n) (r n)) (hr : Tendsto r atTop (𝓝 0)) (ht₀ : ∀ n, 0 < t n)
    (ht : Tendsto t atTop (𝓝 1)) (hu : Measurable u) (hui : Integrable u lineTorusVolume)
    (hu₂ : ∫⁻ p, ENNReal.ofReal (u p ^ 2) ∂lineTorusVolume ≠ ⊤)
    (hu₀ : ∀ p : Circle₂ × Space, 1 ≤ ‖p.2‖ → u p = 0) {f : Circle₂ × Space → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) :
    Tendsto (fun n => ∫ p, lineMollify (K n) (u ∘ lineDilate (t n)) p * f p ∂lineTorusVolume) atTop
      (𝓝 (∫ p, u p * f p ∂lineTorusVolume)) := by
  have hfm : MemLp f 2 lineTorusVolume := hf.memLp_of_hasCompactSupport hfc
  have hf₂ : ∫⁻ p, ENNReal.ofReal (f p ^ 2) ∂lineTorusVolume ≠ ⊤ := by
    rw [← line_ofReal_norm_toLp_sq hfm]
    exact ENNReal.ofReal_ne_top
  have hfu := hfc.uniformContinuous_of_continuous hf
  let I : ℝ := ∫ p, u p * f p ∂lineTorusVolume
  let N : ℝ := ∫ p, ‖u p‖ ∂lineTorusVolume
  have hN : 0 ≤ N := integral_nonneg fun _ => norm_nonneg _
  have hpair (n : ℕ) : ∫ p, lineMollify (K n) (u ∘ lineDilate (t n)) p * f p ∂lineTorusVolume =
      ∫ w, K n w * ((t n ^ 3)⁻¹ * ∫ p, u p * f (lineDilate (t n)⁻¹ p + lineTorusPoint w)
        ∂lineTorusVolume) := by
    rw [integral_lineMollify_mul (hK n) (hu.comp (continuous_lineDilate (t n)).measurable)
      ((lintegral_dilate_sq (ht₀ n) hu).trans_ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu₂))
      hf.measurable hf₂]
    exact integral_congr_ae (Eventually.of_forall fun w =>
      congrArg (K n w * ·) (integral_dilate_continuous (ht₀ n) hu hf (lineTorusPoint w)))
  rw [Metric.tendsto_atTop']
  intro ε hε
  let δ : ℝ := ε / (8 * (N + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨η, hη, hfη⟩ := Metric.uniformContinuous_iff.1 hfu δ hδ
  have hpt : Tendsto (fun w : Cell => ‖lineTorusPoint w‖) (𝓝 0) (𝓝 0) := by
    have h : Tendsto (fun w : Cell => ‖lineTorusPoint w‖) (𝓝 0) (𝓝 ‖lineTorusPoint 0‖) :=
      (continuous_norm.comp continuous_lineTorusPoint).tendsto (0 : Cell)
    have h₀ : lineTorusPoint 0 = 0 := by
      have h₁ := lineTorusPoint_sub 0 0
      rwa [sub_self, sub_self] at h₁
    rwa [h₀, norm_zero] at h
  obtain ⟨ρ, hρ, hρη⟩ := Metric.eventually_nhds_iff.1 (hpt.eventually (gt_mem_nhds (half_pos hη)))
  have hc : Tendsto (fun n => (t n ^ 3)⁻¹) atTop (𝓝 1) := by
    have h := (ht.pow 3).inv₀ (by norm_num)
    simpa using h
  have hc' : Tendsto (fun n => |(t n)⁻¹ - 1|) atTop (𝓝 0) := by
    have h := ((ht.inv₀ one_ne_zero).sub_const 1).abs
    simpa using h
  have hc'' : Tendsto (fun n => |(t n ^ 3)⁻¹ - 1| * |I|) atTop (𝓝 0) := by
    have h := ((hc.sub_const 1).abs).mul_const |I|
    simpa using h
  have hev := (hr.eventually (gt_mem_nhds hρ)).and ((hc.eventually (gt_mem_nhds one_lt_two)).and
    ((hc'.eventually (gt_mem_nhds (half_pos hη))).and
      (hc''.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity)))))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hev
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hn₀ n (le_of_lt hn)
  have hcpos : 0 < (t n ^ 3)⁻¹ := inv_pos.2 (pow_pos (ht₀ n) 3)
  let J : Cell → ℝ := fun w => (t n ^ 3)⁻¹ * ∫ p, u p * f (lineDilate (t n)⁻¹ p + lineTorusPoint w)
    ∂lineTorusVolume
  have hJ (w : Cell) (hw : ‖w‖ ≤ r n) : |J w - I| ≤ ε / 2 := by
    have hbd (p : Circle₂ × Space) :
        ‖u p * f (lineDilate (t n)⁻¹ p + lineTorusPoint w) - u p * f p‖ ≤ ‖u p‖ * δ := by
      rw [← mul_sub, norm_mul]
      rcases le_or_gt 1 ‖p.2‖ with hp | hp
      · rw [hu₀ p hp, norm_zero, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hd : dist (lineDilate (t n)⁻¹ p + lineTorusPoint w) p < η := by
          have he : lineDilate (t n)⁻¹ p + lineTorusPoint w - p =
              ((0, ((t n)⁻¹ - 1) • p.2) : Circle₂ × Space) + lineTorusPoint w := by
            refine Prod.ext ?_ ?_
            · change p.1 + (lineTorusPoint w).1 - p.1 = 0 + (lineTorusPoint w).1
              rw [zero_add, add_sub_cancel_left]
            · change (t n)⁻¹ • p.2 + (lineTorusPoint w).2 - p.2 =
                ((t n)⁻¹ - 1) • p.2 + (lineTorusPoint w).2
              rw [sub_smul, one_smul]
              abel
          rw [dist_eq_norm, he]
          have h₅ : ‖((0, ((t n)⁻¹ - 1) • p.2) : Circle₂ × Space)‖ < η / 2 := by
            rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), norm_smul, Real.norm_eq_abs]
            exact (mul_le_of_le_one_right (abs_nonneg _) hp.le).trans_lt h₃
          have h₆ : ‖lineTorusPoint w‖ < η / 2 := hρη (by
            rw [dist_zero_right]
            exact hw.trans_lt h₁)
          exact (norm_add_le _ _).trans_lt (by linarith)
        exact (Real.dist_eq _ _ ▸ (hfη hd)).le
    have hfb : ∃ M, ∀ p, ‖f p‖ ≤ M := hfc.exists_bound_of_continuous hf
    obtain ⟨M, hM⟩ := hfb
    have hi₁ : Integrable (fun p => u p * f (lineDilate (t n)⁻¹ p + lineTorusPoint w))
        lineTorusVolume := hui.mul_bdd (c := M)
      (hf.comp ((continuous_lineDilate _).add continuous_const)).aestronglyMeasurable
        (Eventually.of_forall fun p => hM _)
    have hi₂ : Integrable (fun p => u p * f p) lineTorusVolume :=
      hui.mul_bdd (c := M) hf.aestronglyMeasurable (Eventually.of_forall fun p => hM _)
    have h₅ : |∫ p, u p * f (lineDilate (t n)⁻¹ p + lineTorusPoint w) ∂lineTorusVolume - I| ≤ N * δ := by
      rw [← integral_sub hi₁ hi₂, ← Real.norm_eq_abs, ← integral_mul_const]
      exact norm_integral_le_of_norm_le (hui.norm.mul_const δ) (Eventually.of_forall hbd)
    have h₆ : J w - I = (t n ^ 3)⁻¹ * (∫ p, u p * f (lineDilate (t n)⁻¹ p + lineTorusPoint w)
        ∂lineTorusVolume - I) + ((t n ^ 3)⁻¹ - 1) * I := by
      change (t n ^ 3)⁻¹ * _ - I = _
      ring
    have h₇ : N * δ ≤ ε / 8 := by
      change N * (ε / (8 * (N + 1))) ≤ ε / 8
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [h₆]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hcpos]
    nlinarith [abs_nonneg (∫ p, u p * f (lineDilate (t n)⁻¹ p + lineTorusPoint w)
      ∂lineTorusVolume - I)]
  have hJm : Measurable J := by
    have h₅ : StronglyMeasurable (uncurry fun (w : Cell) (p : Circle₂ × Space) =>
        u p * f (lineDilate (t n)⁻¹ p + lineTorusPoint w)) :=
      ((hu.comp measurable_snd).mul (hf.measurable.comp
        (((continuous_lineDilate _).measurable.comp measurable_snd).add
          (continuous_lineTorusPoint.measurable.comp measurable_fst)))).stronglyMeasurable
    exact (h₅.integral_prod_right (ν := lineTorusVolume)).measurable.const_mul _
  have hKJ (w : Cell) : ‖K n w * (J w - I)‖ ≤ K n w * (ε / 2) := by
    rw [norm_mul, Real.norm_of_nonneg ((hK n).nonneg w), Real.norm_eq_abs]
    rcases le_or_gt ‖w‖ (r n) with hw | hw
    · exact mul_le_mul_of_nonneg_left (hJ w hw) ((hK n).nonneg w)
    · rw [(hK n).support w hw.le, zero_mul, zero_mul]
  have hKi : Integrable fun w => K n w * (J w - I) :=
    ((hK n).integrable.mul_const (ε / 2)).mono'
      ((hK n).smooth.continuous.measurable.mul (hJm.sub_const I)).aestronglyMeasurable
        (Eventually.of_forall hKJ)
  have h₅ : ∫ w, K n w * J w = (∫ w, K n w * (J w - I)) + I := by
    have h₆ : ∫ w, K n w * I = I := by rw [integral_mul_const, (hK n).integral, one_mul]
    have h₇ := integral_add hKi ((hK n).integrable.mul_const I)
    rw [h₆] at h₇
    rw [← h₇]
    exact integral_congr_ae (Eventually.of_forall fun w => by
      change K n w * J w = K n w * (J w - I) + K n w * I
      ring)
  rw [hpair n, Real.dist_eq]
  change |(∫ w, K n w * J w) - I| < ε
  rw [h₅, add_sub_cancel_right, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hK n).integrable.mul_const (ε / 2))
    (Eventually.of_forall hKJ)).trans_lt ?_
  rw [integral_mul_const, (hK n).integral, one_mul]
  exact half_lt_self hε

end Limit

/-- Pairings with square integrable functions converge if the functions are bounded in `L²` and the
pairings with continuous functions with compact support converge. -/
private theorem tendsto_of_dense {U : ℕ → Lp ℝ 2 lineTorusVolume} {V : Lp ℝ 2 lineTorusVolume} {C : ℝ}
    (hU : ∀ n, ‖U n‖ ≤ C) (h : ∀ f : Circle₂ × Space → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun n => ∫ p, U n p * f p ∂lineTorusVolume) atTop
        (𝓝 (∫ p, V p * f p ∂lineTorusVolume))) {f : Circle₂ × Space → ℝ}
    (hf : MemLp f 2 lineTorusVolume) :
    Tendsto (fun n => ∫ p, U n p * f p ∂lineTorusVolume) atTop
      (𝓝 (∫ p, V p * f p ∂lineTorusVolume)) := by
  have hpair {f : Circle₂ × Space → ℝ} (hf : MemLp f 2 lineTorusVolume)
      (W : Lp ℝ 2 lineTorusVolume) : ∫ p, W p * f p ∂lineTorusVolume = inner ℝ (hf.toLp f) W := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with p hp
    simp only [hp, RCLike.inner_apply, conj_trivial]
  have hreg : Measure.Regular lineTorusVolume :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have hC : 0 ≤ C := (norm_nonneg _).trans (hU 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (4 * (C + ‖V‖ + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨g, hgc, hfg, hg, hgm⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
    (ENNReal.ofReal_pos.2 hδ).ne'
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.1 (h g hg hgc) (ε / 2) (half_pos hε)
  refine ⟨n₀, fun n hn => ?_⟩
  have h₁ := hn₀ n hn
  have hd : ‖hf.toLp f - hgm.toLp g‖ ≤ δ := by
    rw [← MemLp.toLp_sub hf hgm, Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal hδ.le hfg
  rw [Real.dist_eq, hpair hgm, hpair hgm] at h₁
  rw [Real.dist_eq, hpair hf, hpair hf]
  have h₂ : inner ℝ (hf.toLp f) (U n) - inner ℝ (hf.toLp f) V =
      inner ℝ (hf.toLp f - hgm.toLp g) (U n) - inner ℝ (hf.toLp f - hgm.toLp g) V +
        (inner ℝ (hgm.toLp g) (U n) - inner ℝ (hgm.toLp g) V) := by
    rw [inner_sub_left, inner_sub_left]
    ring
  have h₃ := (abs_real_inner_le_norm (hf.toLp f - hgm.toLp g) (U n)).trans
    (mul_le_mul hd (hU n) (norm_nonneg _) hδ.le)
  have h₄ := (abs_real_inner_le_norm (hf.toLp f - hgm.toLp g) V).trans
    (mul_le_mul_of_nonneg_right hd (norm_nonneg V))
  have h₅ : δ * C + δ * ‖V‖ ≤ ε / 4 := by
    change ε / (4 * (C + ‖V‖ + 1)) * C + ε / (4 * (C + ‖V‖ + 1)) * ‖V‖ ≤ ε / 4
    rw [← mul_add, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [norm_nonneg V]
  rw [h₂]
  refine (abs_add_le _ _).trans_lt ?_
  have h₆ := abs_sub (inner ℝ (hf.toLp f - hgm.toLp g) (U n)) (inner ℝ (hf.toLp f - hgm.toLp g) V)
  linarith

/-- Proposition 5.3(ii): a source with `k` weak derivatives along `∂_τ` and in space on the torus
times the unit ball is the weak limit in `L²` of smooth periodic functions, with directional norms
at most three times the norm of the source. -/
theorem exists_smooth_source (S : TimeLineOutwardExtTorusJet k (Metric.ball (0 : Space) 1))
    (hS : ∀ (a c : AcousticMultiIndex k) (i : Fin 4), a.IsSuccessor c i →
      HasTimeLineOutwardExtPartialOn q.lineDirection (Metric.ball (0 : Space) 1) i (S a) (S c)) :
    ∃ (g : ℕ → Ball) (hg : ∀ n, g n ∈ joinedLinearBallPeriodic),
      (∀ n, ‖lineTorusJet q k (hg n)‖ ≤ 3 * ‖S‖) ∧
        ∀ f : Circle₂ × Space → ℝ, MemLp f 2 τB →
          Tendsto (fun n => ∫ p, lineTorusFun (g n) p * f p ∂τB) atTop
            (𝓝 (∫ p, S (AcousticMultiIndex.zero k) p * f p ∂τB)) := by
  let s : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  have hs₀ (n : ℕ) : 0 < s n := by positivity
  have hs₁ (n : ℕ) : s n ≤ 1 / 2 := by
    refine one_div_le_one_div_of_le two_pos ?_
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hs : Tendsto s atTop (𝓝 0) := by
    have h := tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 1
    have h' := (tendsto_add_atTop_iff_nat (f := fun n : ℕ => (1 : ℝ) / (n : ℝ)) 2).2 h
    refine h'.congr fun n => ?_
    push_cast
    rfl
  choose K hK using fun n => exists_lineKernel (hs₀ n)
  let t : ℕ → ℝ := fun n => 1 - s n
  have ht₀ (n : ℕ) : 0 < t n := by
    change 0 < 1 - s n
    linarith [hs₁ n]
  have ht₁ (n : ℕ) : t n ≤ 1 := by
    change 1 - s n ≤ 1
    linarith [hs₀ n]
  have ht₂ (n : ℕ) : 1 / 2 ≤ t n := by
    change 1 / 2 ≤ 1 - s n
    linarith [hs₁ n]
  have htr (n : ℕ) : t n * (1 + s n) < 1 := by
    change (1 - s n) * (1 + s n) < 1
    nlinarith [hs₀ n]
  have ht : Tendsto t atTop (𝓝 1) := by
    have h := hs.const_sub 1
    rwa [sub_zero] at h
  have hfin (n : ℕ) (a : AcousticMultiIndex k) :
      ∫⁻ p, ENNReal.ofReal ((ext S a ∘ lineDilate (t n)) p ^ 2) ∂lineTorusVolume ≠ ⊤ :=
    (lintegral_dilate_sq (ht₀ n) (measurable_ext S a)).trans_ne
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_ext_ne_top S a))
  choose g hg hgS using fun (n : ℕ) (a : AcousticMultiIndex k) => exists_lineMollify_eq (hK n)
    ((measurable_ext S a).comp (continuous_lineDilate (t n)).measurable) (hfin n a)
  let z := AcousticMultiIndex.zero k
  refine ⟨fun n => g n z, fun n => hg n z, fun n =>
    norm_smooth_le (hK n) (ht₀ n) (ht₁ n) (ht₂ n) (htr n) hS (hg n) (hgS n), fun f hf => ?_⟩
  have hmem {u : Circle₂ × Space → ℝ} (hu : Measurable u)
      (hu₂ : ∫⁻ p, ENNReal.ofReal (u p ^ 2) ∂lineTorusVolume ≠ ⊤) : MemLp u 2 lineTorusVolume := by
    refine (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).2
      ⟨(hu.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p => sq_nonneg _)]
    exact hu₂.lt_top
  have hgm (n : ℕ) : Measurable (lineTorusFun (g n z)) := (continuous_lineTorusFun (hg n z)).measurable
  have hsq (n : ℕ) : ∫⁻ p, ENNReal.ofReal (lineTorusFun (g n z) p ^ 2) ∂lineTorusVolume ≤
      ENNReal.ofReal ((3 * ‖S z‖) ^ 2) := by
    rw [hgS n z]
    refine (lintegral_lineMollify_sq_le (hK n) ((measurable_ext S z).comp
      (continuous_lineDilate (t n)).measurable)).trans ?_
    refine (lintegral_dilate_sq (ht₀ n) (measurable_ext S z)).trans_le ?_
    rw [lintegral_ext, ← ENNReal.ofReal_mul (inv_nonneg.2 (pow_nonneg (ht₀ n).le 3)), mul_pow]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    rw [inv_le_comm₀ (pow_pos (ht₀ n) 3) (by norm_num)]
    have h₅ := pow_le_pow_left₀ (by norm_num) (ht₂ n) 3
    norm_num at h₅ ⊢
    linarith
  have hUm (n : ℕ) : MemLp (lineTorusFun (g n z)) 2 lineTorusVolume :=
    hmem (hgm n) ((hsq n).trans_lt ENNReal.ofReal_lt_top).ne
  have hVm : MemLp (ext S z) 2 lineTorusVolume := hmem (measurable_ext S z) (lintegral_ext_ne_top S z)
  have hUn (n : ℕ) : ‖(hUm n).toLp _‖ ≤ 3 * ‖S z‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
    rw [line_ofReal_norm_toLp_sq]
    exact hsq n
  have hVi : Integrable (ext S z) lineTorusVolume := by
    have hfm : IsFiniteMeasure (lineTorusVolume.restrict cyl) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ, cyl, Measure.prod_prod]
      exact ENNReal.mul_lt_top (measure_lt_top _ _) measure_ball_lt_top
    have h₁ : MemLp (S z) 2 (lineTorusVolume.restrict cyl) := by
      rw [restrict_cyl]
      exact Lp.memLp (S z)
    exact (integrable_indicator_iff measurableSet_cyl).2 (h₁.integrable one_le_two)
  have hlim (f : Circle₂ × Space → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) :
      Tendsto (fun n => ∫ p, (hUm n).toLp _ p * f p ∂lineTorusVolume) atTop
        (𝓝 (∫ p, hVm.toLp _ p * f p ∂lineTorusVolume)) := by
    have h₁ (n : ℕ) : ∫ p, (hUm n).toLp _ p * f p ∂lineTorusVolume =
        ∫ p, lineMollify (K n) (ext S z ∘ lineDilate (t n)) p * f p ∂lineTorusVolume := by
      rw [← hgS n z]
      exact integral_congr_ae ((hUm n).coeFn_toLp.mono fun p hp => congrArg (· * f p) hp)
    have h₂ : ∫ p, hVm.toLp _ p * f p ∂lineTorusVolume = ∫ p, ext S z p * f p ∂lineTorusVolume :=
      integral_congr_ae (hVm.coeFn_toLp.mono fun p hp => congrArg (· * f p) hp)
    simp only [h₁, h₂]
    exact tendsto_mollify_continuous hK hs ht₀ ht (measurable_ext S z) hVi (lintegral_ext_ne_top S z)
      (fun p hp => indicator_of_notMem (fun h : p ∈ cyl => absurd (mem_ball_zero_iff.1 h.2)
        (not_lt.2 hp)) _) hf hfc
  have hf' : MemLp (cyl.indicator f) 2 lineTorusVolume := by
    rw [memLp_indicator_iff_restrict measurableSet_cyl.nullMeasurableSet, restrict_cyl]
    exact hf
  have h₁ := tendsto_of_dense hUn hlim hf'
  have h₂ (u : Circle₂ × Space → ℝ) : ∫ p, u p * cyl.indicator f p ∂lineTorusVolume =
      ∫ p, u p * f p ∂τB := by
    have h₃ : (fun p => u p * cyl.indicator f p) = cyl.indicator fun p => u p * f p := by
      funext p
      by_cases hp : p ∈ cyl
      · rw [indicator_of_mem hp, indicator_of_mem hp]
      · rw [indicator_of_notMem hp, indicator_of_notMem hp, mul_zero]
    rw [h₃, integral_indicator measurableSet_cyl, restrict_cyl]
  have h₃ (n : ℕ) : ∫ p, (hUm n).toLp _ p * cyl.indicator f p ∂lineTorusVolume =
      ∫ p, lineTorusFun (g n z) p * f p ∂τB := by
    rw [← h₂]
    exact integral_congr_ae ((hUm n).coeFn_toLp.mono fun p hp => congrArg (· * _) hp)
  have h₄ : ∫ p, hVm.toLp _ p * cyl.indicator f p ∂lineTorusVolume = ∫ p, S z p * f p ∂τB := by
    have h₅ : ∫ p, hVm.toLp _ p * cyl.indicator f p ∂lineTorusVolume =
        ∫ p, ext S z p * cyl.indicator f p ∂lineTorusVolume :=
      integral_congr_ae (hVm.coeFn_toLp.mono fun p hp => congrArg (· * _) hp)
    rw [h₅, h₂]
    have hin : ∀ᵐ p ∂τB, p ∈ cyl := by
      rw [← restrict_cyl]
      exact ae_restrict_mem measurableSet_cyl
    exact integral_congr_ae (hin.mono fun p hp => congrArg (· * f p) (indicator_of_mem hp _))
  simp only [h₃, h₄] at h₁
  exact h₁

end NLW

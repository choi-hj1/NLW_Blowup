module

public import NLW.Acoustic.VanishCloseHighFaceApprox
public import NLW.Acoustic.VanishCloseHighFaceCoefficients
public import NLW.Acoustic.VanishCloseHighFaceParameters

import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The chart points of the carrier

Section 8.7, (8.13) on the face `k = ∞`: the chart point of a point of the extraction on `k = ∞`, in
the frozen coefficients. For the convergence of pairings of the members to integrals over the
carrier of symbols evaluated at such points, see `tendsto_highFamily_pairing` and its hypotheses.

* `highCarrierChart`: the chart point.
* `exists_highCarrier_bounds`: the chart points of the unit carrier lie in one compact set of parameters.
* `HighChart.radius_le`: a small ratio of the scales gives a small relative magnitude.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

/-- The comparison length of a covector with `1 / (2 π)` cycles per radian. -/
@[expose] def highCompareLength (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space)
    (w : WeylTestAmbient) : ℝ :=
  √⟪(2 * Real.pi)⁻¹ • w.2.2.1, B (w.1, w.2.1) ((2 * Real.pi)⁻¹ • w.2.2.1)⟫_ℝ

/-- The chart point of a carrier point in the frozen coefficients, at infinite frequency. -/
@[expose] def highCarrierChart {R : ℝ} (L : GraphJoinPlateauLimitSymbols R) (δ : ℝ)
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (w : WeylTestAmbient) : HighChart :=
  (highSymbolJet L δ (0, (graphJoinChartPhase w.1, w.2.1)),
    (graphJoinChartPhase w.1, w.2.1, compactScaleMul w.2.2.2.2 (highCompareLength B w)⁻¹, 0, 0),
    (w.2.2.1, 0))

theorem chartPhase_mem_torus {x : WeylPhaseAmbient} (hx : x ∈ weylPhaseTorus) :
    graphJoinChartPhase x ∈ torusPhaseSet := by
  have hz (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : z.im ^ 2 + z.re ^ 2 = 1 := by
    rw [mem_sphere_zero_iff_norm] at hz
    have hv := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at hv
    linarith only [hv]
  exact ⟨hz _ hx.1, hz _ hx.2⟩

/-- The comparison length of a unit covector is bounded below. -/
theorem highCompareLength_ge {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ}
    (hκ : 0 < κ) (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (B (p, y) x)) {R : ℝ}
    {w : WeylTestAmbient} (hw : w ∈ highUnitCarrier R) :
    (2 * Real.pi)⁻¹ * √κ ≤ highCompareLength B w := by
  have hu : ‖w.2.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp hw.2.2.1
  have hp : (0 : ℝ) < (2 * Real.pi)⁻¹ := inv_pos.mpr Real.two_pi_pos
  have h := hell w.1 hw.1 w.2.1 ((2 * Real.pi)⁻¹ • w.2.2.1)
  rw [norm_smul, Real.norm_of_nonneg hp.le, hu, mul_one] at h
  refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) h)
  rw [mul_pow, Real.sq_sqrt hκ.le, mul_comm]

/-- The quadratic form of the entries of a linear map. -/
theorem quad_highEntry (T : Space →L[ℝ] Space) (x : Space) :
    HighChart.quad (fun i j ↦ highEntry i j T) x = ⟪x, T x⟫_ℝ := by
  have hx : x = ∑ i, x i • EuclideanSpace.basisFun (Fin 3) ℝ i := by
    refine (((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr' x).symm).trans
      (Finset.sum_congr rfl fun k _ ↦ ?_)
    congr 1
    rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
    simp
  conv_rhs => rw [hx, map_sum]
  simp only [sum_inner, inner_sum, map_smul, real_inner_smul_left, real_inner_smul_right]
  refine Eq.trans ?_ Finset.sum_comm
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    simp only [highEntry]
    ring

/-- The frozen metric is uniformly elliptic over the ball. -/
theorem exists_frozen_elliptic {R : ℝ} (L : GraphJoinPlateauLimitSymbols R) :
    ∃ κ > (0 : ℝ), ∀ θ ∈ torusPhaseSet, ∀ y ∈ closedBall (0 : Space) R, ∀ x : Space,
      κ * ‖x‖ ^ 2 ≤ ⟪x, L.b (L.p₀, (θ, y)) x⟫_ℝ := by
  let K := torusPhaseSet ×ˢ (closedBall (0 : Space) R ×ˢ sphere (0 : Space) 1)
  have hK : IsCompact K :=
    isCompact_torusPhaseSet.prod ((isCompact_closedBall _ _).prod (isCompact_sphere _ _))
  let φ (q : TorusPhase × Space × Space) : ℝ := ⟪L.b (L.p₀, (q.1, q.2.1)) q.2.2, q.2.2⟫_ℝ
  have hφ : Continuous φ := ((L.smooth_metric.continuous.comp (continuous_const.prodMk
    (continuous_fst.prodMk continuous_snd.fst))).clm_apply continuous_snd.snd).inner
      continuous_snd.snd
  have hpos (q) (hq : q ∈ K) : 0 < φ q := L.metric_pos _ hq.1 _ hq.2.1 _ hq.2.2
  obtain ⟨κ, hκ, hmin⟩ : ∃ κ > (0 : ℝ), ∀ q ∈ K, κ ≤ φ q := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun q hq ↦ absurd hq (h ▸ notMem_empty q)⟩
    · obtain ⟨q₀, hq₀, hm⟩ := hK.exists_isMinOn h hφ.continuousOn
      exact ⟨φ q₀, hpos q₀ hq₀, fun q hq ↦ hm hq⟩
  refine ⟨κ, hκ, fun θ hθ y hy x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h := hmin (θ, y, ‖x‖⁻¹ • x) ⟨hθ, hy, mem_sphere_zero_iff_norm.mpr
    (norm_smul_inv_norm (𝕜 := ℝ) hx)⟩
  change κ ≤ ⟪L.b (L.p₀, (θ, y)) (‖x‖⁻¹ • x), ‖x‖⁻¹ • x⟫_ℝ at h
  rw [map_smul, real_inner_smul_left, real_inner_smul_right, real_inner_comm] at h
  have h' := mul_le_mul_of_nonneg_right h (sq_nonneg ‖x‖)
  refine h'.trans_eq ?_
  field_simp

/-- The chart points of the unit carrier are continuous and lie in one compact set of parameters. The
frozen parameter is zero. -/
theorem exists_highCarrier_bounds {R : ℝ} (L : GraphJoinPlateauLimitSymbols R) (hp₀ : L.p₀ = 0)
    (δ : ℝ) {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} (hB : Continuous B) {κ : ℝ}
    (hκ : 0 < κ) (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (B (p, y) x)) :
    ContinuousOn (highCarrierChart L δ B) (highUnitCarrier R) ∧
      ∃ M ≥ (0 : ℝ), ∃ κ₁ > (0 : ℝ), ∀ w ∈ highUnitCarrier R,
        highCarrierChart L δ B w ∈ highParameters R M κ₁ := by
  have hkpos : 0 < (2 * Real.pi)⁻¹ * √κ :=
    mul_pos (inv_pos.mpr Real.two_pi_pos) (Real.sqrt_pos.mpr hκ)
  have hlen (w) (hw : w ∈ highUnitCarrier R) : 0 < highCompareLength B w :=
    hkpos.trans_le (highCompareLength_ge hκ hell hw)
  have hθ : Continuous fun w : WeylTestAmbient ↦ graphJoinChartPhase w.1 :=
    graphJoinChartPhaseCLM.continuous.comp continuous_fst
  have hlc : Continuous (highCompareLength B) := by
    unfold highCompareLength
    have hx : Continuous fun w : WeylTestAmbient ↦ (2 * Real.pi)⁻¹ • w.2.2.1 :=
      continuous_snd.snd.fst.fun_const_smul _
    exact (hx.inner ((hB.comp (continuous_fst.prodMk continuous_snd.fst)).clm_apply hx)).sqrt
  have hj : Continuous fun w : WeylTestAmbient ↦
      highSymbolJet L δ (0, (graphJoinChartPhase w.1, w.2.1)) :=
    (continuous_highSymbolJet L δ).comp (continuous_const.prodMk (hθ.prodMk continuous_snd.fst))
  have hl : Continuous fun w : WeylTestAmbient ↦ w.2.2.2.2 := continuous_snd.snd.snd.snd
  have hs : ContinuousOn (fun w : WeylTestAmbient ↦
      compactScaleMul w.2.2.2.2 (highCompareLength B w)⁻¹) (highUnitCarrier R) := by
    have hi : ContinuousOn (fun w ↦ (highCompareLength B w)⁻¹) (highUnitCarrier R) :=
      hlc.continuousOn.inv₀ fun w hw ↦ (hlen w hw).ne'
    have hm := hl.continuousOn.mul hi
    exact hm.div ((continuous_const.sub hl).continuousOn.add hm) fun w hw ↦
      (compactScaleMul_pos_denominator hw.2.2.2.2 (inv_pos.mpr (hlen w hw))).ne'
  refine ⟨hj.continuousOn.prodMk ((hθ.continuousOn.prodMk (continuous_snd.fst.continuousOn.prodMk
    (hs.prodMk continuousOn_const))).prodMk
      (continuous_snd.snd.fst.continuousOn.prodMk continuousOn_const)), ?_⟩
  obtain ⟨M, hM⟩ := ((isCompact_highUnitCarrier R).image hj).isBounded.exists_norm_le
  obtain ⟨κ₁, hκ₁, hfr⟩ := exists_frozen_elliptic L
  refine ⟨max M 0, le_max_right _ _, κ₁, hκ₁, fun w hw ↦ ?_⟩
  have hu : ‖w.2.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp hw.2.2.1
  have hr := inv_pos.mpr (hlen w hw)
  have hd := compactScaleMul_pos_denominator hw.2.2.2.2 hr
  refine ⟨mem_closedBall_zero_iff.mpr ((hM _ ⟨w, hw, rfl⟩).trans (le_max_left _ _)), fun x ↦ ?_,
    ⟨chartPhase_mem_torus hw.1, hw.2.1, ⟨div_nonneg (mul_nonneg hw.2.2.2.2.1 hr.le) hd.le,
      (div_le_one hd).mpr (by linarith only [hw.2.2.2.2.2])⟩, ⟨le_rfl, zero_le_one⟩,
        ⟨le_rfl, zero_le_one⟩⟩, ?_, ?_, ?_⟩
  · change κ₁ * ‖x‖ ^ 2 ≤ HighChart.quad (fun i j ↦ highEntry i j
      (L.b (0, (graphJoinChartPhase w.1, w.2.1)))) x
    rw [quad_highEntry, ← hp₀]
    exact hfr _ (chartPhase_mem_torus hw.1) _ hw.2.1 x
  · change ‖w.2.2.1‖ ^ 2 + (0 : ℝ) ^ 2 = 1
    rw [hu]
    norm_num
  · change 1 / 2 ≤ ‖w.2.2.1‖
    rw [hu]
    norm_num
  · change 1 / 9 ≤ (1 - (0 : ℝ)) ^ 2 + (0 : ℝ) ^ 2 * ‖w.2.2.1‖ ^ 2
    norm_num

/-- The metric length of a parameter is at most `√(1 + 3 M)`. -/
theorem HighChart.length_le {R M κ : ℝ} {g : HighChart} (hg : g ∈ highParameters R M κ) :
    g.length ≤ √(1 + 3 * M) := by
  have hc := mem_closedBall_zero_iff.mp hg.1
  have hM : 0 ≤ M := (norm_nonneg _).trans hc
  have hb (i j : Fin 3) : |g.1.1 i j| ≤ M :=
    ((norm_le_pi_norm (g.1.1 i) j).trans (norm_le_pi_norm g.1.1 i)).trans
      ((norm_fst_le _).trans hc)
  refine Real.sqrt_le_sqrt ?_
  have hx : ‖g.2.2.1‖ ^ 2 ≤ 1 := by linarith only [hg.2.2.2.1, sq_nonneg g.2.2.2]
  have he : g.2.2.2 ^ 2 ≤ 1 := by linarith only [hg.2.2.2.1, sq_nonneg ‖g.2.2.1‖]
  have h (i j : Fin 3) : g.1.1 i j * (g.2.2.1 i * g.2.2.1 j) ≤
      M * ((g.2.2.1 i ^ 2 + g.2.2.1 j ^ 2) / 2) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul (hb i j) ?_ (abs_nonneg _) hM
    rw [abs_le]
    constructor <;> nlinarith only [sq_nonneg (g.2.2.1 i + g.2.2.1 j),
      sq_nonneg (g.2.2.1 i - g.2.2.1 j)]
  have hn : ‖g.2.2.1‖ ^ 2 = g.2.2.1 0 ^ 2 + g.2.2.1 1 ^ 2 + g.2.2.1 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hq : HighChart.quad g.1.1 g.2.2.1 ≤ 3 * M * ‖g.2.2.1‖ ^ 2 := by
    refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h i j).trans_eq ?_
    rw [hn]
    simp only [Fin.sum_univ_three]
    ring
  have h₃ : 3 * M * ‖g.2.2.1‖ ^ 2 ≤ 3 * M := mul_le_of_le_one_right (by positivity) hx
  change g.2.2.2 ^ 2 + HighChart.quad g.1.1 g.2.2.1 ≤ 1 + 3 * M
  linarith only [he, hq, h₃]

/-- The compact radius is at most `c a` times the metric length, where `a = s / (1 - s)`. -/
theorem HighChart.radius_le {c Λ a : ℝ} {g : HighChart} (hc : 0 ≤ c) (hs : g.2.1.2.2.1 ∈ Ico (0 : ℝ) 1)
    (hΛ : g.length ≤ Λ) (ha : g.2.1.2.2.1 / (1 - g.2.1.2.2.1) ≤ a) :
    g.radius c ≤ a * (c * Λ) := by
  have h₁ : 0 < 1 - g.2.1.2.2.1 := sub_pos.mpr hs.2
  have hl : 0 ≤ c * g.length := mul_nonneg hc (Real.sqrt_nonneg _)
  have h₂ : g.radius c ≤ g.2.1.2.2.1 / (1 - g.2.1.2.2.1) * (c * g.length) := by
    unfold HighChart.radius
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (mul_nonneg hs.1 hl) h₁
      (le_add_of_nonneg_right (mul_nonneg hs.1 hl))
  exact h₂.trans (mul_le_mul ha (mul_le_mul_of_nonneg_left hΛ hc) hl
    ((div_nonneg hs.1 h₁.le).trans ha))

end NLW

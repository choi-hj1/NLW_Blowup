module

public import NLW.Acoustic.VanishCloseLowActualGramLimit
public import NLW.Acoustic.VanishCloseLowActualRatio
public import NLW.Acoustic.VanishCloseLowLimitFast

import NLW.Acoustic.VanishCloseLowActualFree
import NLW.Acoustic.VanishCloseLowActualFormZero
import NLW.Acoustic.VanishCloseLowActualTransform
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The slow pairings of the position component

Step 2 of the proof of Lemma 8.11. Let the pairings of the fields `⟨ξ⟩ ŵ` in the frozen metric
converge to a measure `μ`. Then the pairings of the position components `Op(λ) w` with the tests of
the low window converge to the integrals against `⟨d, B d⟩ μ`, where `d` is the direction: the
symbol `(λ / ⟨ξ⟩)²` tends to the quadratic form of the metric at high frequencies.

* `vanishCloseLowRayQuad`: the quadratic form of the metric in the coordinates of a ray.
* `tendsto_lowActual_position_pairing`: the convergence.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace NLW

local notation "CT" => ScalarCoordinates 3
local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "Ray" => (Fin 11 → ℝ)
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Mat" => (Space →L[ℝ] Space)
local notation "Metric₃" => (WeylPhaseAmbient × Space → Space →L[ℝ] Space)
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)
local notation "Op" => vanishCloseLowActualSymbolOp
local notation "Le" => VanishCloseLowActualLe
local notation "𝓟" => physicalCarrierAngularProfile
local notation "⟪" u ", " v "⟫ₗ" => vanishCloseLowActualInner u v

section Quad

/-- The quadratic form of the metric in the direction of a ray. -/
@[expose] def vanishCloseLowRayQuad (B : Metric₃) (x : Ray) : ℝ :=
  let d : Space := WithLp.toLp 2 ![x 7, x 8, x 9]
  ⟪d, B (((x 0 : ℂ) + x 1 * Complex.I, (x 2 : ℂ) + x 3 * Complex.I),
    WithLp.toLp 2 ![x 4, x 5, x 6]) d⟫_ℝ

private theorem continuous_triple (i j k : Fin 11) :
    Continuous fun x : Ray ↦ (WithLp.toLp 2 ![x i, x j, x k] : Space) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l ↦ ?_)
  fin_cases l
  exacts [continuous_apply i, continuous_apply j, continuous_apply k]

theorem continuous_vanishCloseLowRayQuad {B : Metric₃} (hB : Continuous B) :
    Continuous (vanishCloseLowRayQuad B) := by
  have hp : Continuous fun x : Ray ↦
      (((x 0 : ℂ) + x 1 * Complex.I, (x 2 : ℂ) + x 3 * Complex.I) : WeylPhaseAmbient) := by
    fun_prop
  exact (continuous_triple 7 8 9).inner
    ((hB.comp (hp.prodMk (continuous_triple 4 5 6))).clm_apply (continuous_triple 7 8 9))

theorem vanishCloseLowRayQuad_point (B : Metric₃) (p : WeylPhaseAmbient) (y d : Space) (r : ℝ) :
    vanishCloseLowRayQuad B (vanishCloseLowRayPoint p y d r) = ⟪d, B (p, y) d⟫_ℝ := by
  have he (v : Space) : (WithLp.toLp 2 ![v 0, v 1, v 2] : Space) = v := by
    ext i
    fin_cases i <;> rfl
  have hp : (((p.1.re : ℂ) + p.1.im * Complex.I, (p.2.re : ℂ) + p.2.im * Complex.I) :
      WeylPhaseAmbient) = p := Prod.ext (Complex.re_add_im _) (Complex.re_add_im _)
  have h : vanishCloseLowRayQuad B (vanishCloseLowRayPoint p y d r) =
      ⟪(WithLp.toLp 2 ![d 0, d 1, d 2] : Space),
        B (((p.1.re : ℂ) + p.1.im * Complex.I, (p.2.re : ℂ) + p.2.im * Complex.I),
          WithLp.toLp 2 ![y 0, y 1, y 2]) (WithLp.toLp 2 ![d 0, d 1, d 2])⟫_ℝ := rfl
  rw [h, he, he, hp]

/-- The test of a product. -/
theorem vanishCloseLowTest_mul (f g : Ray → ℝ) (x : WeylTestAmbient) :
    vanishCloseLowTest (fun r ↦ f r * g r) x = vanishCloseLowTest f x *
      g (vanishCloseLowRayPoint x.1 x.2.1 x.2.2.1 (graphJoinCompactMagnitude x)) :=
  (mul_assoc _ _ _).symm

end Quad

section Small

variable {outer c D κ : ℝ} {ho : 0 < outer} {f G : Ray → ℝ} {B : Metric₃}
  {phase : ℕ → ℝ → WeylPhaseAmbient} {A : ℕ → ℝ → Space → Mat} {H : ℕ → ℝ → ℝ}

/-- The closeness of the derivatives of order zero is the closeness of the values. -/
theorem norm_sub_le_of_iteratedFDeriv_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F₁ F₂ : Space → E} {y : Space} {e : ℝ}
    (h : ‖iteratedFDeriv ℝ 0 F₁ y - iteratedFDeriv ℝ 0 F₂ y‖ ≤ e) : ‖F₁ y - F₂ y‖ ≤ e := by
  have h₁ := (iteratedFDeriv ℝ 0 F₁ y - iteratedFDeriv ℝ 0 F₂ y).le_opNorm fun _ ↦ 0
  rw [Fin.prod_univ_zero, mul_one] at h₁
  exact h₁.trans h

/-- The square of the symbol `λ / ⟨ξ⟩`. -/
private theorem ratio_mul_conj {M : ℝ → Space → Mat} (hκ : 0 < κ)
    (hE : ∀ t y v, κ * ‖v‖ ^ 2 ≤ ⟪v, M t y v⟫_ℝ) (t : ℝ) (y ξ : Space) :
    vanishCloseLowActualRatio M t y ξ * conj (vanishCloseLowActualRatio M t y ξ) =
      (((J ξ)⁻¹ ^ 2 + ⟪(J ξ)⁻¹ • ξ, M t y ((J ξ)⁻¹ • ξ)⟫_ℝ : ℝ) : ℂ) := by
  have h₁ : (0 : ℝ) ≤ 1 + ⟪ξ, M t y ξ⟫_ℝ :=
    add_nonneg zero_le_one ((by positivity : 0 ≤ κ * ‖ξ‖ ^ 2).trans (hE t y ξ))
  have h₂ : vanishCloseLowActualRatio M t y ξ =
      ((√(1 + ⟪ξ, M t y ξ⟫_ℝ) * (J ξ)⁻¹ : ℝ) : ℂ) := (Complex.ofReal_mul _ _).symm
  rw [h₂, Complex.conj_ofReal, ← Complex.ofReal_mul, map_smul, real_inner_smul_left,
    real_inner_smul_right, mul_mul_mul_comm, Real.mul_self_sqrt h₁]
  exact congrArg _ (by ring)

/-- At high frequencies the symbol of a test, multiplied by `(λ / ⟨ξ⟩)²`, is close to the symbol of
the product of the test and an approximation of the quadratic form of the metric. -/
private theorem eventually_small (hκ : 0 < κ)
    (hE : ∀ k t y v, κ * ‖v‖ ^ 2 ≤ ⟪v, A k t y v⟫_ℝ)
    (hA : VanishCloseLowActualMetric outer c D B phase A) {F e : ℝ} (hF : ∀ x, |f x| ≤ F)
    (he : 0 < e) (hG : ∀ x, |G x - vanishCloseLowRayQuad B x| ≤ e) :
    ∀ᶠ k in atTop, ∀ t > 0, ∀ y ξ, e⁻¹ + 1 ≤ ‖ξ‖ →
      ‖vanishCloseLowAngleSymbol ho (fun x ↦ f x.2) (phase k) (A k) (H k) (fun _ ↦ 0) t y ξ *
          vanishCloseLowActualRatio (A k) t y ξ * conj (vanishCloseLowActualRatio (A k) t y ξ) +
        -1 * vanishCloseLowAngleSymbol ho (fun x ↦ f x.2 * G x.2) (phase k) (A k) (H k)
          (fun _ ↦ 0) t y ξ‖ ≤ F * (3 * e) := by
  filter_upwards [hA.close 0 (Nat.zero_le _) e he] with k hk t ht y ξ hξ
  have hF₀ : 0 ≤ F := (abs_nonneg _).trans (hF 0)
  obtain ⟨-, -, hχK, hχ₁, -⟩ := graph_source_cutoff_spec ho (lt_add_one outer)
  set d : Space := (J ξ)⁻¹ • ξ with hd
  set r : Ray := vanishCloseLowRayPoint (phase k t) y d
    ((2 * Real.pi)⁻¹ * (H k t * vanishCloseLowActualRoot (A k t y) ξ)) with hr
  set χ : ℝ := graphSourceCutoff ho (lt_add_one outer) y with hχ
  have h₁ : vanishCloseLowAngleSymbol ho (fun x ↦ f x.2) (phase k) (A k) (H k) (fun _ ↦ 0) t y ξ =
      ((χ * f r : ℝ) : ℂ) := rfl
  have h₂ : vanishCloseLowAngleSymbol ho (fun x ↦ f x.2 * G x.2) (phase k) (A k) (H k)
      (fun _ ↦ 0) t y ξ = ((χ * (f r * G r) : ℝ) : ℂ) := rfl
  rw [h₁, h₂, mul_assoc, ratio_mul_conj hκ (hE k), ← hd]
  have h₃ : ((χ * f r : ℝ) : ℂ) * (((J ξ)⁻¹ ^ 2 + ⟪d, A k t y d⟫_ℝ : ℝ) : ℂ) +
      -1 * ((χ * (f r * G r) : ℝ) : ℂ) =
        ((χ * (f r * ((J ξ)⁻¹ ^ 2 + ⟪d, A k t y d⟫_ℝ - G r)) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h₃, Complex.norm_real, Real.norm_eq_abs]
  by_cases hy : y ∈ closedBall (0 : Space) (outer + 1)
  swap
  · have h : χ = 0 := image_eq_zero_of_notMem_tsupport
      (f := graphSourceCutoff ho (lt_add_one outer)) fun h ↦ hy (ball_subset_closedBall (hχK h))
    rw [h, zero_mul, abs_zero]
    positivity
  have hJ₁ : 1 ≤ J ξ := one_le_japaneseBracket ξ
  have hξJ : ‖ξ‖ ≤ J ξ := norm_le_japaneseBracket ξ
  have hJ : (J ξ)⁻¹ ≤ e := by
    refine inv_le_of_inv_le₀ he ?_
    linarith only [hξ, hξJ]
  have hJ₂ : (J ξ)⁻¹ ^ 2 ≤ e := by
    refine (pow_le_of_le_one (inv_nonneg.2 (zero_le_one.trans hJ₁)) (inv_le_one_of_one_le₀ hJ₁)
      two_ne_zero).trans hJ
  have hd₁ : ‖d‖ ≤ 1 := by
    rw [hd, norm_smul, norm_inv, Real.norm_of_nonneg (zero_le_one.trans hJ₁),
      inv_mul_le_iff₀ (zero_lt_one.trans_le hJ₁), mul_one]
    exact hξJ
  have hAB : |⟪d, A k t y d⟫_ℝ - ⟪d, B (phase k t, y) d⟫_ℝ| ≤ e := by
    have h := norm_sub_le_of_iteratedFDeriv_zero (hk t ht.le y hy)
    have h₄ : ⟪d, A k t y d⟫_ℝ - ⟪d, B (phase k t, y) d⟫_ℝ = ⟪d, (A k t y - B (phase k t, y)) d⟫_ℝ :=
      (inner_sub_right _ _ _).symm
    rw [h₄]
    refine (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hd₁).trans
      ((ContinuousLinearMap.le_of_opNorm_le_of_le _ h hd₁).trans_eq (mul_one e)))
  have hGr : |G r - ⟪d, B (phase k t, y) d⟫_ℝ| ≤ e := by
    have h := hG r
    rwa [hr, vanishCloseLowRayQuad_point, ← hr] at h
  have h₄ : |(J ξ)⁻¹ ^ 2 + ⟪d, A k t y d⟫_ℝ - G r| ≤ 3 * e := by
    have h₅ := abs_le.1 hAB
    have h₆ := abs_le.1 hGr
    have h₇ : 0 ≤ (J ξ)⁻¹ ^ 2 := by positivity
    exact abs_le.2 ⟨by linarith only [h₅.1, h₆.2, h₇, he], by linarith only [h₅.2, h₆.1, hJ₂]⟩
  rw [abs_mul, abs_mul]
  refine (mul_le_of_le_one_left (by positivity) ?_).trans
    (mul_le_mul (hF r) h₄ (abs_nonneg _) hF₀)
  rw [abs_of_nonneg (hχ₁ y).1]
  exact (hχ₁ y).2

end Small

section Main

variable {outer c' D' κ D N : ℝ} {K : Set Space} {y₀ : Space} {A : ℕ → ℝ → Space → Mat}
  {H : ℕ → ℝ → ℝ} {w : ℕ → CT → ℂ} {ε : ℕ → ℝ} {Bf : Metric₃} {phase : ℕ → ℝ → WeylPhaseAmbient}

private theorem abs_test_le {f : Ray → ℝ} {F : ℝ} (hF : ∀ x, |f x| ≤ F) (x : WeylTestAmbient) :
    |vanishCloseLowTest f x| ≤ F := by
  rw [vanishCloseLowTest, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans (hF _)

/-- The integral against the approximation of the quadratic form. -/
private theorem integral_test_le {f G : Ray → ℝ} {F e : ℝ} (hf : ContDiff ℝ ∞ f)
    (hG : ContDiff ℝ ∞ G) (hBf : Continuous Bf) (hF : ∀ x, |f x| ≤ F)
    (hGe : ∀ x, |G x - vanishCloseLowRayQuad Bf x| ≤ e) (μ : Measure (Carrier outer))
    [IsFiniteMeasure μ] :
    |(∫ x : Carrier outer, vanishCloseLowTest (fun r ↦ f r * G r) x ∂μ) -
      ∫ x : Carrier outer, vanishCloseLowTest f x *
        ⟪x.val.2.2.1, Bf (x.val.1, x.val.2.1) x.val.2.2.1⟫_ℝ ∂μ| ≤ F * e * μ.real univ := by
  have hint {u : (Carrier outer) → ℝ} (hu : Continuous u) : Integrable u μ :=
    hu.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hc₁ : Continuous fun x : Carrier outer ↦ vanishCloseLowTest (fun r ↦ f r * G r) x :=
    (contDiff_vanishCloseLowTest (hf.mul hG)).continuous.comp continuous_subtypeVal
  have hd : Continuous fun x : WeylTestAmbient ↦ x.2.2.1 := by fun_prop
  have hp : Continuous fun x : WeylTestAmbient ↦ (x.1, x.2.1) := by fun_prop
  have hc₂ : Continuous fun x : Carrier outer ↦ vanishCloseLowTest f x *
      ⟪x.val.2.2.1, Bf (x.val.1, x.val.2.1) x.val.2.2.1⟫_ℝ :=
    ((contDiff_vanishCloseLowTest hf).continuous.mul
      (hd.inner ((hBf.comp hp).clm_apply hd))).comp continuous_subtypeVal
  rw [← integral_sub (hint hc₁) (hint hc₂), ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const (.of_forall fun x ↦ ?_)
  rw [vanishCloseLowTest_mul, ← mul_sub, Real.norm_eq_abs, abs_mul]
  have h := hGe (vanishCloseLowRayPoint x.val.1 x.val.2.1 x.val.2.2.1
    (graphJoinCompactMagnitude x.val))
  rw [vanishCloseLowRayQuad_point] at h
  exact mul_le_mul (abs_test_le hF _) h (abs_nonneg _) ((abs_nonneg _).trans (hF 0))

/-- Step 2 of the proof of Lemma 8.11. Let the displacements `w k` be supported in positive times,
with bounded bracket norms and `L²` norms `ε k → 0`, let the metrics of the members converge to the
frozen metric `Bf`, and let the pairings of `⟨ξ⟩ ŵ` in the frozen metric converge to `μ`. Then the
pairings of the position components with the tests of the low window converge to the integrals
against `⟨d, Bf d⟩ μ`. -/
theorem tendsto_lowActual_position_pairing (hO : 0 < outer) (hK : IsCompact K) (hy₀ : y₀ ∉ K)
    (hKo : closedBall (0 : Space) (outer + 1) ⊆ K) (hκ : 0 < κ)
    (hAK : ∀ k, VanishCloseLowActualField K y₀ D (A k))
    (hellA : ∀ k t y v, κ * ‖v‖ ^ 2 ≤ ⟪v, A k t y v⟫_ℝ)
    (hA : VanishCloseLowActualMetric outer c' D' Bf phase A) (hc' : 0 < c') (hBf : ContDiff ℝ 6 Bf)
    (hEll : ∀ q ∈ weylPhaseTorus, ∀ y v, c' * ‖v‖ ^ 2 ≤ ⟪v, Bf (q, y) v⟫_ℝ)
    (hph : ∀ k t, phase k t ∈ weylPhaseTorus) (hpm : ∀ k, Measurable (phase k))
    (hH : ∀ k t, 0 < H k t) (hHm : ∀ k, Measurable (H k)) (hw : ∀ k, ContDiff ℝ ∞ (w k))
    (hwc : ∀ k, HasCompactSupport (w k)) (hw₀ : ∀ k, ∀ x ∈ tsupport (w k), 0 < x.1)
    (hN : ∀ k, Le 1 (𝓟 (w k)) N) (hwε : ∀ k, Le 0 (𝓟 (w k)) (ε k)) (hε : Tendsto ε atTop (𝓝 0))
    {μ : Measure (Carrier outer)} [IsFiniteMeasure μ]
    (hμ : ∀ g : WeylTestAmbient → ℝ, ContDiff ℝ ∞ g → Tendsto (vanishCloseLowSlowPairing hO Bf phase
      H (fun k ↦ rowsBracketField (w k)) g) atTop (𝓝 (∫ x : Carrier outer, g x ∂μ)))
    {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold}) :
    Tendsto (vanishCloseLowSlowPairing hO Bf phase H (fun k ↦ vanishCloseLowTwoPi
      (vanishCloseLowActualPosition y₀ (A k) (w k))) (vanishCloseLowTest f)) atTop
        (𝓝 (∫ x : Carrier outer, vanishCloseLowTest f x *
          ⟪x.val.2.2.1, Bf (x.val.1, x.val.2.1) x.val.2.2.1⟫_ℝ ∂μ)) := by
  have hN₀ : 0 ≤ N := (hN 0).nonneg
  obtain ⟨F, hF⟩ : ∃ F : ℝ, ∀ x, |f x| ≤ F := hf.continuous.bounded_above_of_compact_support hfc
  have hF₀ : 0 ≤ F := (abs_nonneg _).trans (hF 0)
  -- the two fields
  let z (k : ℕ) : FT → ℂ := vanishCloseLowActualBracket (w k)
  let x (k : ℕ) : FT → ℂ := vanishCloseLowActualPosition y₀ (A k) (w k)
  have hzero (k : ℕ) (t : ℝ) (ht : t ≤ 0) (ξ : Space) : 𝓟 (w k) (t, ξ) = 0 :=
    physicalCarrierAngularProfile_eq_zero (fun y ↦ image_eq_zero_of_notMem_tsupport
      fun hm ↦ (hw₀ k _ hm).not_ge ht) ξ
  have hz₀ (k : ℕ) (t : ℝ) (ht : t ≤ 0) (ξ : Space) : z k (t, ξ) = 0 := by
    change _ * 𝓟 (w k) (t, ξ) = 0
    rw [hzero k t ht, mul_zero]
  have hx₀ (k : ℕ) (t : ℝ) (ht : t ≤ 0) (ξ : Space) : x k (t, ξ) = 0 :=
    vanishCloseLowActualSymbolOp_eq_zero _ (hzero k t ht) ξ
  have hz (k : ℕ) := lowActual_bracket_le (hw k) (hwc k) (hN k) (hwε k)
  obtain ⟨C₁, hC₁, hpos⟩ := exists_lowActual_position_bounds (D := D) hK hy₀ hκ
  have hx (k : ℕ) := hpos (hAK k) (hellA k) (hw k) (hwc k) (hN k) (hwε k)
  have hzfree : free_of_bounded_frequencies MFT z :=
    free_of_vanishCloseLowActualLe (fun k ↦ (hz k).2.1) (fun k ↦ (hz k).2.2) hε
  have hxfree : free_of_bounded_frequencies MFT x :=
    free_of_vanishCloseLowActualLe (fun k ↦ (hx k).2.1) (fun k ↦ (hx k).2.2)
      (by simpa only [mul_zero] using hε.const_mul C₁)
  -- the pairings as quadratic forms
  let a (f : Ray → ℝ) (k : ℕ) : Sym :=
    vanishCloseLowAngleSymbol hO (fun x ↦ f x.2) (phase k) (A k) (H k) fun _ ↦ 0
  have hform {f : Ray → ℝ} (hf : VanishCloseLowAngleFunction fun x : ℝ × Ray ↦ f x.2) {M : ℝ}
      {u : ℕ → FT → ℂ} (hu₀ : ∀ k t, t ≤ 0 → ∀ x, u k (t, x) = 0)
      (hu : free_of_bounded_frequencies MFT u) (huM : ∀ k, Le 0 (u k) M) :
      Tendsto (fun k ↦ vanishCloseLowSlowPairing hO Bf phase H (fun k ↦ vanishCloseLowTwoPi (u k))
        (vanishCloseLowTest f) k - (⟪Op y₀ (a f k) (u k), u k⟫ₗ).re) atTop (𝓝 0) :=
    tendsto_vanishCloseLowAngle_form (ho := hO) (Θ := fun _ _ ↦ 0) (θ := fun _ _ ↦ Circle.exp 0)
      hK hy₀ hKo hκ hAK hellA hA hc' hBf hEll hph hpm hH hHm (fun _ ↦ measurable_const)
      (fun _ _ ↦ rfl) hf (fun k t ↦ max 1 (Real.log (1 / H k t))) (fun k t ht ↦ hu₀ k t ht.le) hu huM
  have hangle {f : Ray → ℝ} (hf : VanishCloseLowAngleFunction fun x : ℝ × Ray ↦ f x.2) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ k, VanishCloseLowActualSymbol K y₀ 0 M (a f k) := by
    obtain ⟨M, hM, h⟩ := exists_vanishCloseLowAngle_symbol hO hK hy₀ hKo D hκ hf
    exact ⟨M, hM, fun k ↦ h (hAK k) (hellA k) (hH k) (hHm k) measurable_const (hpm k) (hph k)⟩
  have hf₀ := vanishCloseLowAngleFunction_const hf hfs
  obtain ⟨M, hM, ha⟩ := hangle hf₀
  obtain ⟨C, hC, hratio⟩ := exists_lowActual_position_ratio_le (D := D) hK hy₀ hκ hM
  have h₁ := hform hf₀ hx₀ hxfree fun k ↦ (hx k).2.1
  have h₂ : Tendsto (fun k ↦ C * (ε k * N)) atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero] using (hε.mul_const N).const_mul C
  obtain ⟨M₁, hM₁, hroot⟩ := exists_lowActual_root_symbol K y₀ D hκ
  obtain ⟨M₂, hM₂, -, hj⟩ := exists_lowActual_bracket_symbols K y₀
  let q (k : ℕ) : Sym := vanishCloseLowActualRatio (A k)
  have hq (k : ℕ) : VanishCloseLowActualSymbol K y₀ 0 (2 ^ 14 * (M₁ * M₂)) (q k) := by
    have h := (hroot (hAK k) (hellA k)).mul hj
    rwa [add_neg_cancel] at h
  let s (k : ℕ) : Sym := fun t y ξ ↦ a f k t y ξ * q k t y ξ * conj (q k t y ξ)
  have hs (k : ℕ) : VanishCloseLowActualSymbol K y₀ 0
      (2 ^ 14 * (2 ^ 14 * (M * (2 ^ 14 * (M₁ * M₂))) * (2 ^ 14 * (M₁ * M₂)))) (s k) := by
    have h := ((ha k).mul (hq k)).mul (hq k).conj_symbol
    simpa only [add_zero] using h
  -- the bound for each `e`
  let T := ∫ x : Carrier outer, vanishCloseLowTest f x *
    ⟪x.val.2.2.1, Bf (x.val.1, x.val.2.1) x.val.2.2.1⟫_ℝ ∂μ
  let C₀ : ℝ := 4 + (2 * ((F * 3 + 1) * N) + 1) * N + F * μ.real univ
  have hC₀ : 0 < C₀ := by positivity
  have hmain (e : ℝ) (he : 0 < e) : ∀ᶠ k in atTop, |vanishCloseLowSlowPairing hO Bf phase H
      (fun k ↦ vanishCloseLowTwoPi (x k)) (vanishCloseLowTest f) k - T| ≤ C₀ * e := by
    obtain ⟨G, hG, hGe, -⟩ := (continuous_vanishCloseLowRayQuad
      hBf.continuous).exists_contDiff_approx ⊤ (ε := fun _ ↦ e) continuous_const fun _ ↦ he
    have hGe' (x : Ray) : |G x - vanishCloseLowRayQuad Bf x| ≤ e := by
      rw [← Real.dist_eq]
      exact (hGe x).le
    have hfG : VanishCloseLowAngleFunction fun x : ℝ × Ray ↦ f x.2 * G x.2 :=
      vanishCloseLowAngleFunction_const (hf.mul hG) ((tsupport_mul_subset_left).trans hfs)
    obtain ⟨M', hM', hb⟩ := hangle (f := fun x ↦ f x * G x) hfG
    let b (k : ℕ) : Sym := a (fun x ↦ f x * G x) k
    have hd (k : ℕ) := (hs k).add ((hb k).const_mul (c := fun _ ↦ -1) measurable_const
      (D := 1) fun _ ↦ by simp)
    have h₃ := eventually_lowActual_op_le hK hy₀ hd (η := F * (3 * e) + e) (Λ := e⁻¹ + 1)
      (by positivity) ((eventually_small (ho := hO) (H := H) hκ hellA hA hF he hGe').mono
        fun k hk t ht y ξ hξ ↦ (hk t ht y ξ hξ).trans (le_add_of_nonneg_right he.le))
      (fun k ↦ (hz k).1) hz₀ (fun k ↦ (hz k).2.1) (fun k ↦ (hz k).2.2) hε he
    have h₄ := hform (f := fun x ↦ f x * G x) hfG hz₀ hzfree fun k ↦ (hz k).2.1
    have h₅ := hμ _ (contDiff_vanishCloseLowTest (hf.mul hG))
    have h₆ := integral_test_le hf hG hBf.continuous hF hGe' μ
    have hfield : (fun k ↦ vanishCloseLowTwoPi (z k)) = fun k ↦ rowsBracketField (w k) :=
      funext fun k ↦ vanishCloseLowTwoPi_bracket (w k)
    rw [hfield] at h₄
    obtain ⟨C₂, -, hop⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 0) (r := 0) (r' := 0)
      (hs 0).nonneg (by norm_num) (by norm_num)
    obtain ⟨C₃, -, hop'⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 0) (r := 0) (r' := 0) hM'
      (by norm_num) (by norm_num)
    have hsplit (k : ℕ) : ⟪Op y₀ (fun t y ξ ↦ s k t y ξ + -1 * b k t y ξ) (z k), z k⟫ₗ =
        ⟪Op y₀ (s k) (z k), z k⟫ₗ - ⟪Op y₀ (b k) (z k), z k⟫ₗ := by
      have hz' : Le (-0) (z k) N := by rw [neg_zero]; exact (hz k).2.1
      rw [← vanishCloseLowActualInner_sub_left (hop (hs k) (hz k).2.1) (hop' (hb k) (hz k).2.1) hz']
      refine congrArg (⟪·, z k⟫ₗ) (funext fun x ↦ ?_)
      have h₇ := vanishCloseLowActualOp_amp_add (hs k) ((hb k).const_mul (c := fun _ ↦ -1)
        measurable_const (D := 1) fun _ ↦ by simp) hK hy₀ (by norm_num) (by norm_num) (hz k).1 x
      have h₈ := vanishCloseLowActualOp_amp_smul y₀ (fun _ ↦ -1) (b k) (z k) x
      refine (h₇.trans (congrArg (Op y₀ (s k) (z k) x + ·) h₈)).trans ?_
      change Op y₀ (s k) (z k) x + -1 * Op y₀ (b k) (z k) x =
        Op y₀ (s k) (z k) x - Op y₀ (b k) (z k) x
      ring
    filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.1 h₁).eventually_le_const he,
      h₂.eventually_le_const he, h₃, (tendsto_zero_iff_norm_tendsto_zero.1 h₄).eventually_le_const he,
      (tendsto_iff_norm_sub_tendsto_zero.1 h₅).eventually_le_const he] with k e₁ e₂ e₃ e₄ e₅
    have r₂ := (Complex.abs_re_le_norm _).trans (((hratio (hAK k) (hellA k) (hw k) (hwc k) (hN k)
      (hwε k) (ha k))).trans e₂)
    have hz' : Le (-0) (z k) N := by rw [neg_zero]; exact (hz k).2.1
    have r₃ := (Complex.abs_re_le_norm _).trans (norm_vanishCloseLowActualInner_le e₃ hz')
    change |(⟪Op y₀ (fun t y ξ ↦ s k t y ξ + -1 * b k t y ξ) (z k), z k⟫ₗ).re| ≤ _ at r₃
    change |(⟪Op y₀ (a f k) (x k), x k⟫ₗ - ⟪Op y₀ (s k) (z k), z k⟫ₗ).re| ≤ e at r₂
    rw [hsplit, Complex.sub_re] at r₃
    rw [Complex.sub_re] at r₂
    rw [Real.norm_eq_abs] at e₁ e₄ e₅
    change |vanishCloseLowSlowPairing hO Bf phase H (fun k ↦ rowsBracketField (w k))
      (vanishCloseLowTest fun x ↦ f x * G x) k - (⟪Op y₀ (b k) (z k), z k⟫ₗ).re| ≤ e at e₄
    have r₆ : F * e * μ.real univ = F * μ.real univ * e := by ring
    have r₇ : (2 * ((F * (3 * e) + e) * N) + e) * N = (2 * ((F * 3 + 1) * N) + 1) * N * e := by ring
    rw [r₆] at h₆
    rw [r₇] at r₃
    have hC : C₀ * e = 4 * e + (2 * ((F * 3 + 1) * N) + 1) * N * e + F * μ.real univ * e := by
      dsimp only [C₀]
      ring
    rw [hC]
    have b₁ := abs_le.1 e₁
    have b₂ := abs_le.1 r₂
    have b₃ := abs_le.1 r₃
    have b₄ := abs_le.1 e₄
    have b₅ := abs_le.1 e₅
    have b₆ := abs_le.1 h₆
    exact abs_le.2 ⟨by linarith only [b₁.1, b₂.1, b₃.1, b₄.2, b₅.1, b₆.1],
      by linarith only [b₁.2, b₂.2, b₃.2, b₄.1, b₅.2, b₆.2]⟩
  refine Metric.tendsto_nhds.2 fun η hη ↦ ?_
  filter_upwards [hmain (η / (2 * C₀)) (by positivity)] with k hk
  rw [Real.dist_eq]
  refine hk.trans_lt ?_
  rw [show C₀ * (η / (2 * C₀)) = η / 2 by field_simp]
  exact half_lt_self hη

end Main

end NLW

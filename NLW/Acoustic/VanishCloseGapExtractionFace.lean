module

public import NLW.Acoustic.VanishCloseGapExtractionWeak
public import NLW.Acoustic.VanishCloseSymbolsCompare

import all NLW.Acoustic.VanishCloseGapExtraction
import all NLW.Acoustic.VanishCloseGapExtractionWeak
import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Gap nullity of the rescaled sign measures

(8.24) and step 3 of the proof of Lemma 8.10. The magnitude slot of the carrier uses a comparison
metric and the Fourier variable `ξ`, while the frozen equation has frequency equal to the graph
length of `2 π ξ`. The covariance therefore holds after the magnitude slots are multiplied by the
ratio of the two lengths, which is `2 π` times the factor of `vanishCloseRescale`.

* `vanishCloseGapRescale`: multiplication of the two magnitude slots by a positive
  function on the carrier.
* `VanishCloseGapFastExtraction.faceCovariance`: the frozen covariance
  `VanishCloseGapFaceCovariance` of the rescaled sign measures.
* `exists_vanishCloseGap_compared_windows`: windows for which the measures rescaled by
  `vanishCloseRescale` satisfy the numerical and zero-mass conditions of
  `GraphJoinPlateauSignGapFaceData`. The centers and widths are those of (2.20) divided by `2 π`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set WithLp
open scoped ComplexOrder ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise NNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CMat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

section Rescale

private theorem vanishCloseGap_scaleMul_mem {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hr : 0 < r) :
    compactScaleMul s r ∈ Icc (0 : ℝ) 1 := by
  have hd := compactScaleMul_pos_denominator hs hr
  exact ⟨div_nonneg (mul_nonneg hs.1 hr.le) hd.le, (div_le_one hd).2 (by linarith only [hs.2])⟩

private theorem vanishCloseGap_scaleMul_lt_one {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hr : 0 < r) :
    compactScaleMul s r < 1 ↔ s < 1 := by
  rw [compactScaleMul, div_lt_one (compactScaleMul_pos_denominator hs hr)]
  constructor <;> intro h <;> linarith only [h]

private theorem vanishCloseGap_scaleMul_pos {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hr : 0 < r) :
    0 < compactScaleMul s r ↔ 0 < s := by
  rw [compactScaleMul, div_pos_iff_of_pos_right (compactScaleMul_pos_denominator hs hr),
    mul_pos_iff_of_pos_right hr]

private theorem vanishCloseGap_scaleMul_eq_zero {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hr : 0 < r) :
    compactScaleMul s r = 0 ↔ s = 0 := by
  rw [compactScaleMul, div_eq_zero_iff, or_iff_left (compactScaleMul_pos_denominator hs hr).ne',
    mul_eq_zero, or_iff_left hr.ne']

variable {outer : ℝ}

private theorem vanishCloseGap_carrier_mem (x : Carrier outer) :
    x.val ∈ weylPhaseTorus ×ˢ (closedBall (0 : Space) (outer + 1) ×ˢ
      (closedBall (0 : Space) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) := x.property

private theorem vanishCloseGap_carrier_u (x : Carrier outer) : x.val.2.2.2.1 ∈ Icc (0 : ℝ) 1 :=
  (vanishCloseGap_carrier_mem x).2.2.2.1

private theorem vanishCloseGap_carrier_l (x : Carrier outer) : x.val.2.2.2.2 ∈ Icc (0 : ℝ) 1 :=
  (vanishCloseGap_carrier_mem x).2.2.2.2

/-- Multiplication of the two magnitude slots of the carrier by a positive function. -/
@[expose] def vanishCloseGapRescale {f : (Carrier outer) → ℝ} (hf₀ : ∀ x, 0 < f x)
    (x : Carrier outer) : Carrier outer :=
  ⟨(x.val.1, x.val.2.1, x.val.2.2.1,
      compactScaleMul x.val.2.2.2.1 (f x), compactScaleMul x.val.2.2.2.2 (f x)), by
    have h : x.val ∈ weylPhaseTorus ×ˢ (closedBall (0 : Space) (outer + 1) ×ˢ
      (closedBall (0 : Space) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) := x.property
    have hd {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : compactScaleMul s (f x) ∈ Icc (0 : ℝ) 1 := by
      have hd := compactScaleMul_pos_denominator hs (hf₀ x)
      exact ⟨div_nonneg (mul_nonneg hs.1 (hf₀ x).le) hd.le,
        (div_le_one hd).2 (by linarith only [hs.2])⟩
    exact ⟨h.1, h.2.1, h.2.2.1, hd h.2.2.2.1, hd h.2.2.2.2⟩⟩

private theorem continuous_carrier_u :
    Continuous fun x : Carrier outer ↦ x.val.2.2.2.1 :=
  continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
    (continuous_snd.comp continuous_subtypeVal)))

private theorem continuous_carrier_l :
    Continuous fun x : Carrier outer ↦ x.val.2.2.2.2 :=
  continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
    (continuous_snd.comp continuous_subtypeVal)))

theorem continuous_vanishCloseGapRescale {f : (Carrier outer) → ℝ} (hf : Continuous f)
    (hf₀ : ∀ x, 0 < f x) : Continuous (vanishCloseGapRescale hf₀) := by
  have hm {s : (Carrier outer) → ℝ} (hs : Continuous s) (hs' : ∀ x, s x ∈ Icc (0 : ℝ) 1) :
      Continuous fun x ↦ compactScaleMul (s x) (f x) :=
    (hs.mul hf).div ((continuous_const.sub hs).add (hs.mul hf))
      fun x ↦ (compactScaleMul_pos_denominator (hs' x) (hf₀ x)).ne'
  refine Continuous.subtype_mk ?_ _
  exact (continuous_fst.comp continuous_subtypeVal).prodMk
    ((continuous_fst.comp (continuous_snd.comp continuous_subtypeVal)).prodMk
      ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
        continuous_subtypeVal))).prodMk
          ((hm continuous_carrier_u vanishCloseGap_carrier_u).prodMk
            (hm continuous_carrier_l vanishCloseGap_carrier_l))))

/-- At finite magnitude the rescaling multiplies the magnitude by the function. -/
theorem graphJoinCompactMagnitude_vanishCloseGapRescale {f : (Carrier outer) → ℝ}
    (hf₀ : ∀ x, 0 < f x) {x : Carrier outer} (hx : x.val.2.2.2.1 < 1) :
    graphJoinCompactMagnitude (vanishCloseGapRescale hf₀ x).val =
      f x * graphJoinCompactMagnitude x.val := by
  have hd := (compactScaleMul_pos_denominator (vanishCloseGap_carrier_u x) (hf₀ x)).ne'
  have hu : 1 - x.val.2.2.2.1 ≠ 0 := (sub_pos.mpr hx).ne'
  change compactScaleMul x.val.2.2.2.1 (f x) / (1 - compactScaleMul x.val.2.2.2.1 (f x)) =
    f x * (x.val.2.2.2.1 / (1 - x.val.2.2.2.1))
  generalize f x = r at *
  generalize x.val.2.2.2.1 = u at *
  have hs : 1 - compactScaleMul u r = (1 - u) / (1 - u + u * r) := by
    rw [compactScaleMul, eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd]
    ring
  rw [hs, compactScaleMul, div_div_div_cancel_right₀ hd]
  ring

/-- The rescaling preserves and reflects the finite logarithmic face. -/
theorem vanishCloseGapRescale_mem_finiteLogFace {f : (Carrier outer) → ℝ}
    (hf₀ : ∀ x, 0 < f x) (x : Carrier outer) :
    vanishCloseGapRescale hf₀ x ∈ graphJoinFiniteLogFace outer ↔
      x ∈ graphJoinFiniteLogFace outer :=
  and_congr (vanishCloseGap_scaleMul_eq_zero (vanishCloseGap_carrier_l x) (hf₀ x))
    (vanishCloseGap_scaleMul_lt_one (vanishCloseGap_carrier_u x) (hf₀ x))

end Rescale

section Covariance

variable {outer : ℝ}

/-- (8.24): a weak frozen equation at frequency `f k` for slow weights in the carrier becomes the
equation at the magnitude slot for the measures rescaled by `f`. -/
private theorem vanishCloseGap_weak_map {V : C(ℝ, ℝ)} (hV : Periodic V (2 * Real.pi))
    {ν : Fin 4 → Measure (Circle × Carrier outer)} [∀ j, IsFiniteMeasure (ν j)]
    {f r : (Carrier outer) → ℝ} (hf : Continuous f) (hf₀ : ∀ x, 0 < f x) (hr : Continuous r)
    (hrT : ∀ x, r (vanishCloseGapRescale hf₀ x) = r x)
    (h : ∀ (φ : WeylTestAmbient → ℝ) (a b : ℝ) (R : ℝ → CMat), 0 < a → b < 1 →
      ContDiff ℝ ∞ φ → (∀ x, φ x ≠ 0 → x.2.2.2.1 ∈ Icc a b) → ContDiff ℝ ∞ R →
      Periodic R (2 * Real.pi) → (∀ t, (R t).IsHermitian) →
      weylMatrixMeasureTraceIntegral ν (fun z ↦ φ z.2 • vanishCloseGapMatrix V R (r z.2)
        (f z.2 * graphJoinCompactMagnitude z.2.val) z.1) = 0) :
    VanishCloseGapWeakCovariance V r
      (fun j ↦ (ν j).map (Prod.map id (vanishCloseGapRescale hf₀))) := by
  intro φ a b R ha hb hφ hs hR hper hherm
  let T := vanishCloseGapRescale hf₀
  have hT : Continuous T := continuous_vanishCloseGapRescale hf hf₀
  let K : Set (Carrier outer) := {x | (T x).val.2.2.2.1 ∈ Icc a b}
  have hK : IsCompact K := (isClosed_Icc.preimage (continuous_carrier_u.comp hT)).isCompact
  obtain ⟨ε₀, hε₀, hε₁⟩ := hK.exists_forall_le' (a := 0)
    (f := fun x : Carrier outer ↦ min x.val.2.2.2.1 (1 - x.val.2.2.2.1))
    (continuous_carrier_u.min (continuous_const.sub continuous_carrier_u)).continuousOn
    fun x hx ↦ lt_min
      ((vanishCloseGap_scaleMul_pos (vanishCloseGap_carrier_u x) (hf₀ x)).mp (ha.trans_le hx.1))
      (sub_pos.mpr ((vanishCloseGap_scaleMul_lt_one (vanishCloseGap_carrier_u x) (hf₀ x)).mp
        (hx.2.trans_lt hb)))
  let ε := min ε₀ (1 / 4)
  have hε : 0 < ε := lt_min hε₀ (by norm_num)
  have hε' : ε ≤ 1 / 4 := min_le_right _ _
  let χ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2 - ε, 1 / 2 - ε / 2, by linarith, by linarith⟩
  have hχ₁ (x : Carrier outer) (hx : x ∈ K) : χ x.val.2.2.2.1 = 1 := by
    have h₁ := (min_le_left ε₀ (1 / 4)).trans (hε₁ x hx)
    have h₂ : ε ≤ x.val.2.2.2.1 := h₁.trans (min_le_left _ _)
    have h₃ : ε ≤ 1 - x.val.2.2.2.1 := h₁.trans (min_le_right _ _)
    apply χ.one_of_mem_closedBall
    rw [mem_closedBall, Real.dist_eq, abs_le]
    change -(1 / 2 - ε) ≤ _ ∧ _ ≤ 1 / 2 - ε
    constructor <;> linarith
  have hχ₀ (u : ℝ) (hu : χ u ≠ 0) : u ∈ Icc (ε / 2) (1 - ε / 2) := by
    have hm : u ∈ Function.support χ := hu
    rw [χ.support_eq, mem_ball, Real.dist_eq, abs_lt] at hm
    have h1 : -(1 / 2 - ε / 2) < u - 1 / 2 := hm.1
    have h2 : u - 1 / 2 < 1 / 2 - ε / 2 := hm.2
    constructor <;> linarith
  let M (z : Circle × Carrier outer) : CMat :=
    vanishCloseGapMatrix V R (r z.2) (f z.2 * graphJoinCompactMagnitude z.2.val) z.1
  let g (j : Fin 4) : C(Circle × Carrier outer, ℝ) :=
    ⟨fun z ↦ vanishCloseGapProbe j (χ z.2.val.2.2.2.1 • M z),
      (vanishCloseGapProbe j).continuous.comp (continuous_vanishCloseGap_weighted hV hR hper hf
        hf₀ hr (χ.continuous.comp continuous_carrier_u) (half_pos hε) (by linarith)
          fun x hx ↦ hχ₀ _ hx)⟩
  have hg (w : C(Carrier outer, ℝ)) : ∑ j, ∫ z, w z.2 * g j z ∂ν j = 0 := by
    refine vanishCloseGap_extend_smooth ν g (fun ψ hψ ↦ ?_) w
    have hψs : ContDiff ℝ ∞ fun x : WeylTestAmbient ↦ ψ x * χ x.2.2.2.1 :=
      hψ.mul (χ.contDiff.comp (contDiff_fst.comp (contDiff_snd.comp
        (contDiff_snd.comp contDiff_snd))))
    refine Eq.trans ?_ (h (fun x ↦ ψ x * χ x.2.2.2.1) (ε / 2) (1 - ε / 2) R (half_pos hε)
      (by linarith) hψs (fun x hx ↦ hχ₀ _ (right_ne_zero_of_mul hx)) hR hper hherm)
    unfold weylMatrixMeasureTraceIntegral
    refine Finset.sum_congr rfl fun j _ ↦ integral_congr_ae (.of_forall fun z ↦ ?_)
    change ψ z.2.val * vanishCloseGapProbe j (χ z.2.val.2.2.2.1 • M z) =
      vanishCloseGapProbe j ((ψ z.2.val * χ z.2.val.2.2.2.1) • M z)
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
  have hP : Continuous (Prod.map id T : (Circle × Carrier outer) → (Circle × Carrier outer)) :=
    continuous_id.prodMap hT
  let N (z : Circle × Carrier outer) : CMat :=
    φ z.2 • vanishCloseGapMatrix V R (r z.2) (graphJoinCompactMagnitude z.2.val) z.1
  have hN : Continuous N := by
    refine (continuous_vanishCloseGap_weighted hV hR hper (f := fun _ ↦ 1) continuous_const
      (fun _ ↦ one_pos) hr (hφ.continuous.comp continuous_subtypeVal) ha hb
        fun x hx ↦ hs _ hx).congr fun z ↦ ?_
    rw [one_mul]
    rfl
  refine Eq.trans ?_ (hg ⟨fun x ↦ φ (T x).val,
    hφ.continuous.comp (continuous_subtypeVal.comp hT)⟩)
  change (∑ j, ∫ z, vanishCloseGapProbe j (N z) ∂(ν j).map (Prod.map id T)) = _
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine (integral_map hP.aemeasurable
    ((vanishCloseGapProbe j).continuous.comp hN).aestronglyMeasurable).trans ?_
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  change vanishCloseGapProbe j (φ (T z.2).val • vanishCloseGapMatrix V R (r (T z.2))
    (graphJoinCompactMagnitude (T z.2).val) z.1) =
      φ (T z.2).val * vanishCloseGapProbe j (χ z.2.val.2.2.2.1 • M z)
  rw [map_smul, smul_eq_mul]
  by_cases hz : φ (T z.2).val = 0
  · rw [hz, zero_mul, zero_mul]
  · have hzK : z.2 ∈ K := hs _ hz
    have hu : z.2.val.2.2.2.1 < 1 :=
      (vanishCloseGap_scaleMul_lt_one (vanishCloseGap_carrier_u z.2) (hf₀ z.2)).mp
        (hzK.2.trans_lt hb)
    rw [hχ₁ _ hzK, one_smul, hrT, graphJoinCompactMagnitude_vanishCloseGapRescale hf₀ hu]

/-- (8.24): the extended extraction and the finite-scale covariance give the frozen covariance of
the rescaled sign measures on every slab of positive finite magnitudes. The function `f` is the
ratio of the frozen frequency to the magnitude slot, and `r` the normalization of the first field of
the pair. -/
theorem VanishCloseGapFastExtraction.faceCovariance {ho : 0 < outer}
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {phase : ℕ → ℝ → WeylPhaseAmbient}
    {H : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → Circle} {Z Y : ℕ → ST → ℂ} {μ : Fin 4 → Measure (Carrier outer)}
    (E : VanishCloseGapFastExtraction ho B phase H θ Z Y μ)
    {V : C(ℝ, ℝ)} (hV : Periodic V (2 * Real.pi)) {f r : (Carrier outer) → ℝ}
    (hf : Continuous f) (hf₀ : ∀ x, 0 < f x) (hr : Continuous r) (hr₀ : ∀ x, 0 < r x)
    (hrT : ∀ x, r (vanishCloseGapRescale hf₀ x) = r x)
    (h : VanishCloseGapPrelimitCovariance V ho B phase H θ Z Y f r)
    {p m : Measure (Carrier outer)} (hsplit : p + m = (1 / 2 : ℝ≥0) • (μ 0 + μ 1))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    VanishCloseGapFaceCovariance V hV (p.map (vanishCloseGapRescale hf₀))
      (m.map (vanishCloseGapRescale hf₀)) a b := by
  have := E.isFiniteMeasure
  let T := vanishCloseGapRescale hf₀
  have hT : Measurable T := (continuous_vanishCloseGapRescale hf hf₀).measurable
  have hP : Measurable (Prod.map id T : (Circle × Carrier outer) → (Circle × Carrier outer)) :=
    measurable_id.prodMap hT
  refine vanishCloseGapFaceCovariance_of_weak hV ha hab
    (ν := fun j ↦ (E.ν j).map (Prod.map id T)) (fun s hs ↦ ?_) ⟨r, hr⟩ hr₀
    (vanishCloseGap_weak_map hV hf hf₀ hr hrT fun φ a b R ha hb hφ hs hR hper hherm ↦
      E.integral_symbol_eq_zero hV hf hf₀ hr h ha hb hφ hs hR hper hherm) (c := 1 / 2) ?_
  · have he : weylMatrixMeasure (fun j ↦ (E.ν j).map (Prod.map id T)) s =
        weylMatrixMeasure E.ν (Prod.map id T ⁻¹' s) := by
      unfold weylMatrixMeasure
      congr 1
      funext j
      exact map_measureReal_apply hP hs
    rw [he]
    exact E.posSemidef _ (hP hs)
  · have hj (j : Fin 4) : ((E.ν j).map (Prod.map id T)).map Prod.snd = (μ j).map T := by
      rw [Measure.map_map measurable_snd hP, ← E.map_snd j, Measure.map_map hT measurable_snd]
      rfl
    rw [hj, hj, ← Measure.map_add _ _ hT, ← Measure.map_add _ _ hT, hsplit]
    refine le_of_eq (Measure.ext fun s hs ↦ ?_)
    rw [Measure.map_apply hT hs, smul_apply, smul_apply, Measure.map_apply hT hs]

end Covariance

section Compared

variable {outer : ℝ} (L : GraphJoinPlateauLimitSymbols (outer + 1))
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}

private theorem vanishCloseGap_quad_pos {A : Space →L[ℝ] Space} {d : Space} (hd : ‖d‖ ≤ 1)
    (hA : ∀ ζ ∈ sphere (0 : Space) 1, 0 < ⟪A ζ, ζ⟫_ℝ) : 0 < vanishCloseQuad A d := by
  unfold vanishCloseQuad
  have h₁ : ‖d‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hd
  by_cases h : d = 0
  · rw [h, map_zero, inner_zero_left, norm_zero]
    norm_num
  · have hn : 0 < ‖d‖ := norm_pos_iff.mpr h
    have hζ := hA (‖d‖⁻¹ • d) (by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
    rw [map_smul, inner_smul_left, inner_smul_right] at hζ
    have hi : (0 : ℝ) < ‖d‖⁻¹ := inv_pos.mpr hn
    have h₂ : 0 < ⟪A d, d⟫_ℝ := pos_of_mul_pos_right (pos_of_mul_pos_right hζ hi.le) hi.le
    linarith

private theorem vanishCloseGap_quad_metric_pos (x : Carrier outer) :
    0 < vanishCloseQuad (L.b (L.p₀, graphJoinChartPhase x.val.1, x.val.2.1)) x.val.2.2.1 :=
  vanishCloseGap_quad_pos (mem_closedBall_zero_iff.mp (vanishCloseGap_carrier_mem x).2.2.1)
    (L.metric_pos _ (vanishClose_chartPhase_mem x) _ (vanishCloseGap_carrier_mem x).2.1)

private theorem continuous_vanishCloseGap_quad {A : (Carrier outer) → Space →L[ℝ] Space}
    (hA : Continuous A) : Continuous fun x : Carrier outer ↦ vanishCloseQuad (A x) x.val.2.2.1 := by
  have hd : Continuous fun x : Carrier outer ↦ x.val.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_subtypeVal))
  exact ((hA.clm_apply hd).inner hd).add (continuous_const.sub (hd.norm.pow 2))

private theorem continuous_vanishCloseGap_quad_metric : Continuous fun x : Carrier outer ↦
    vanishCloseQuad (L.b (L.p₀, graphJoinChartPhase x.val.1, x.val.2.1)) x.val.2.2.1 :=
  continuous_vanishCloseGap_quad (L.smooth_metric.continuous.comp (continuous_const.prodMk
    ((graphJoinChartPhaseCLM.continuous.comp (continuous_fst.comp continuous_subtypeVal)).prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_subtypeVal)))))

/-- The graph length of the direction slot: the ratio of the metric root to the Euclidean
root at large frequency. It normalizes the first field of the basic extraction. -/
@[expose] def vanishCloseGapMetricRatio (x : Carrier outer) : ℝ :=
  Real.sqrt (vanishCloseQuad (L.b (L.p₀, graphJoinChartPhase x.val.1, x.val.2.1)) x.val.2.2.1)

theorem vanishCloseGapMetricRatio_pos (x : Carrier outer) : 0 < vanishCloseGapMetricRatio L x :=
  Real.sqrt_pos.mpr (vanishCloseGap_quad_metric_pos L x)

theorem continuous_vanishCloseGapMetricRatio : Continuous (vanishCloseGapMetricRatio L) :=
  Real.continuous_sqrt.comp (continuous_vanishCloseGap_quad_metric L)

theorem vanishCloseGapMetricRatio_rescale {f : (Carrier outer) → ℝ} (hf₀ : ∀ x, 0 < f x)
    (x : Carrier outer) :
    vanishCloseGapMetricRatio L (vanishCloseGapRescale hf₀ x) = vanishCloseGapMetricRatio L x := rfl

/-- The factor between the comparison metric and the frozen metric is continuous on the
carrier, although the ray field on the logarithmic face is not. -/
theorem continuous_vanishCloseFactor_carrier (hB : Continuous Bcomp) {κ : ℝ} (hκ : 0 < κ)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x)) :
    Continuous fun x : Carrier outer ↦ vanishCloseFactor L Bcomp x.val := by
  have hB₀ (x : Carrier outer) :
      0 < vanishCloseQuad (Bcomp (x.val.1, x.val.2.1)) x.val.2.2.1 := by
    refine vanishCloseGap_quad_pos
      (mem_closedBall_zero_iff.mp (vanishCloseGap_carrier_mem x).2.2.1) fun ζ hζ ↦ ?_
    have h := hell x.val.1 (vanishCloseGap_carrier_mem x).1 x.val.2.1 ζ
    rw [mem_sphere_zero_iff_norm.mp hζ, one_pow, mul_one, real_inner_comm] at h
    exact hκ.trans_le h
  have hBc : Continuous fun x : Carrier outer ↦
      vanishCloseQuad (Bcomp (x.val.1, x.val.2.1)) x.val.2.2.1 :=
    continuous_vanishCloseGap_quad (hB.comp ((continuous_fst.comp continuous_subtypeVal).prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_subtypeVal))))
  have he (x : Carrier outer) : vanishCloseFactor L Bcomp x.val = Real.sqrt
      (vanishCloseQuad (L.b (L.p₀, graphJoinChartPhase x.val.1, x.val.2.1)) x.val.2.2.1 /
        vanishCloseQuad (Bcomp (x.val.1, x.val.2.1)) x.val.2.2.1) := by
    have h : 0 < vanishCloseRatio L Bcomp x.val :=
      Real.sqrt_pos.mpr (div_pos (vanishCloseGap_quad_metric_pos L x) (hB₀ x))
    rw [vanishCloseFactor, ite_eq_left h]
    rfl
  simp only [he]
  exact Real.continuous_sqrt.comp ((continuous_vanishCloseGap_quad_metric L).div hBc
    fun x ↦ (hB₀ x).ne')

/-- The ratio of the frozen frequency, the graph length of `2 π ξ`, to the magnitude slot. -/
@[expose] def vanishCloseGapFrequencyRatio
    (Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (x : Carrier outer) : ℝ :=
  2 * Real.pi * vanishCloseFactor L Bcomp x.val

theorem vanishCloseGapFrequencyRatio_pos (x : Carrier outer) :
    0 < vanishCloseGapFrequencyRatio L Bcomp x :=
  mul_pos Real.two_pi_pos (vanishCloseFactor_pos L Bcomp x.val)

/-- Zero mass on a band for the measures rescaled to the frozen frequency gives zero mass on
the band divided by `2 π` for the measures rescaled by `vanishCloseRescale`. -/
private theorem vanishCloseGap_ae_compared (hB : Continuous Bcomp)
    (hf : Continuous (vanishCloseGapFrequencyRatio L Bcomp)) {p m : Measure (Carrier outer)}
    {n w : ℝ}
    (h : ∀ᵐ x ∂(p.map (vanishCloseGapRescale (vanishCloseGapFrequencyRatio_pos L (Bcomp := Bcomp))) +
      m.map (vanishCloseGapRescale (vanishCloseGapFrequencyRatio_pos L (Bcomp := Bcomp)))),
      x ∈ graphJoinFiniteLogFace outer → 2 * w ≤ |graphJoinCompactMagnitude x.val - n|) :
    ∀ᵐ x ∂(p.map (vanishCloseRescale L Bcomp) + m.map (vanishCloseRescale L Bcomp)),
      x ∈ graphJoinFiniteLogFace outer →
        2 * (w / (2 * Real.pi)) ≤ |graphJoinCompactMagnitude x.val - n / (2 * Real.pi)| := by
  have hT := (continuous_vanishCloseGapRescale hf (vanishCloseGapFrequencyRatio_pos L)).measurable
  have hS := measurable_vanishCloseRescale L hB
  have hms (a c : ℝ) : MeasurableSet {x : Carrier outer | x ∈ graphJoinFiniteLogFace outer →
      a ≤ |graphJoinCompactMagnitude x.val - c|} := by
    refine measurableSet_graphJoinFiniteLogFace.imp (measurableSet_le measurable_const ?_)
    exact continuous_abs.measurable.comp
      ((measurable_graphJoinCompactMagnitude.comp measurable_subtypeVal).sub measurable_const)
  rw [← Measure.map_add _ _ hT, ae_map_iff hT.aemeasurable (hms _ _)] at h
  rw [← Measure.map_add _ _ hS, ae_map_iff hS.aemeasurable (hms _ _)]
  refine h.mono fun x hx hface ↦ ?_
  have hx₀ : x ∈ graphJoinFiniteLogFace outer :=
    (vanishCloseGapRescale_mem_finiteLogFace
      (f := fun x : Carrier outer ↦ vanishCloseFactor L Bcomp x.val)
      (fun x ↦ vanishCloseFactor_pos L Bcomp x.val) x).mp hface
  have h₁ := hx ((vanishCloseGapRescale_mem_finiteLogFace _ x).mpr hx₀)
  rw [graphJoinCompactMagnitude_vanishCloseGapRescale _ hx₀.2] at h₁
  rw [graphJoinCompactMagnitude_vanishCloseRescale L Bcomp hx₀.2]
  have hπ := Real.two_pi_pos
  have he : vanishCloseGapFrequencyRatio L Bcomp x * graphJoinCompactMagnitude x.val - n =
      2 * Real.pi * (vanishCloseFactor L Bcomp x.val * graphJoinCompactMagnitude x.val -
        n / (2 * Real.pi)) := by
    unfold vanishCloseGapFrequencyRatio
    field_simp
  rw [he, abs_mul, abs_of_pos hπ] at h₁
  rw [← mul_div_assoc, div_le_iff₀ hπ, mul_comm |_|]
  exact h₁

end Compared

/-- (2.20) and step 3 of the proof of Lemma 8.10: for every sufficiently large odd exponent there
are windows satisfying the numerical conditions of `GraphJoinPlateauSignGapFaceData`, and for these
windows the zero-mass condition holds for the sign measures rescaled by `vanishCloseRescale`, for
every extraction with the fast angle which satisfies the finite-scale covariance at the frozen graph
frequency. -/
theorem exists_vanishCloseGap_compared_windows :
    ∃ M : ℝ, 1 ≤ M ∧ ∃ p₀ : ℕ, 3 ≤ p₀ ∧
      ∀ {p : ℕ} {P v : ℝ → ℝ}, Odd p → p₀ ≤ p →
        (∀ t, HasDerivAt P (v t) t) →
        (∀ t, HasDerivAt v (-(P t ^ p)) t) → 0 < P 0 → v 0 = 0 →
        IsLeast {r : ℝ | 0 < r ∧ Periodic P r} (2 * Real.pi) →
        ∀ (hVc : Continuous fun t ↦ (p : ℝ) * P t ^ (p - 1)),
        let V : C(ℝ, ℝ) := ⟨fun t ↦ (p : ℝ) * P t ^ (p - 1), hVc⟩
        ∃ n w : ℕ → ℝ,
          (∀ j, 0 < w j) ∧ (∀ j, w j < n j) ∧ Monotone n ∧ (∀ t, ∃ j, t < n j) ∧
          (∀ j, n (j + 1) + w (j + 1) ≤ M * (n j - w j)) ∧
          ∀ {outer : ℝ} {ho : 0 < outer} (L : GraphJoinPlateauLimitSymbols (outer + 1))
            {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ}
            {phase : ℕ → ℝ → WeylPhaseAmbient} {H : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → Circle}
            {Z Y : ℕ → ST → ℂ} {μ : Fin 4 → Measure (Carrier outer)}
            (_ : VanishCloseGapFastExtraction ho Bcomp phase H θ Z Y μ)
            {r : (Carrier outer) → ℝ} {μP μM : Measure (Carrier outer)}
            [IsFiniteMeasure μP] [IsFiniteMeasure μM],
            Continuous Bcomp → 0 < κ →
            (∀ q ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (q, y) x)) →
            (r = (fun _ ↦ 1) ∨ r = vanishCloseGapMetricRatio L) →
            VanishCloseGapPrelimitCovariance V ho Bcomp phase H θ Z Y
              (vanishCloseGapFrequencyRatio L Bcomp) r →
            μP + μM = (1 / 2 : ℝ≥0) • (μ 0 + μ 1) →
            ∀ j, ∀ᵐ x ∂(μP.map (vanishCloseRescale L Bcomp) + μM.map (vanishCloseRescale L Bcomp)),
              x ∈ graphJoinFiniteLogFace outer →
                2 * w j ≤ |graphJoinCompactMagnitude x.val - n j| := by
  obtain ⟨M, hM, p₀, hp₀, hwin⟩ := exists_vanishCloseGap_windows
  refine ⟨M, hM, p₀, hp₀, ?_⟩
  intro p P v hp hpp hP hv hP₀ hv₀ hleast hVc V
  obtain ⟨hper, hVs, n, w, hw, hw4, hwn, hmono, hunb, -, hratio, hco⟩ :=
    hwin hp hpp hP hv hP₀ hv₀ hleast hVc
  have hπ := Real.two_pi_pos
  have hper' : Periodic V Real.pi := hper
  have hV : Periodic V (2 * Real.pi) := by
    have h2 := hper'.nat_mul 2
    rwa [Nat.cast_ofNat] at h2
  refine ⟨fun j ↦ n j / (2 * Real.pi), fun j ↦ w j / (2 * Real.pi), fun j ↦ div_pos (hw j) hπ,
    fun j ↦ div_lt_div_of_pos_right (hwn j) hπ,
    fun i j hij ↦ div_le_div_of_nonneg_right (hmono hij) hπ.le, fun t ↦ ?_, fun j ↦ ?_, ?_⟩
  · obtain ⟨j, hj⟩ := hunb (t * (2 * Real.pi))
    exact ⟨j, (lt_div_iff₀ hπ).mpr hj⟩
  · rw [← add_div, ← sub_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hratio j) hπ.le
  · intro outer ho L Bcomp κ phase H θ Z Y μ E r μP μM _ _ hB hκ hell hr hpre hsplit j
    obtain ⟨s, h, c, hs, hh, hsmall, hc, hcoercive⟩ := hco j
    have hf : Continuous (vanishCloseGapFrequencyRatio L Bcomp) :=
      continuous_const.mul (continuous_vanishCloseFactor_carrier L hB hκ hell)
    have hf₀ := vanishCloseGapFrequencyRatio_pos L (Bcomp := Bcomp)
    have hrc : Continuous r ∧ (∀ x, 0 < r x) ∧ ∀ x, r (vanishCloseGapRescale hf₀ x) = r x := by
      rcases hr with rfl | rfl
      · exact ⟨continuous_const, fun _ ↦ one_pos, fun _ ↦ rfl⟩
      · exact ⟨continuous_vanishCloseGapMetricRatio L, vanishCloseGapMetricRatio_pos L,
          vanishCloseGapMetricRatio_rescale L hf₀⟩
    have hT := (continuous_vanishCloseGapRescale hf hf₀).measurable
    have hcov := E.faceCovariance hV hf hf₀ hrc.1 hrc.2.1 hrc.2.2 hpre hsplit
      (a := n j - 2 * w j) (b := n j + 2 * w j) (by linarith [hw j, hw4 j]) (by linarith [hw j])
    have := Measure.isFiniteMeasure_map μP (vanishCloseGapRescale hf₀)
    have := Measure.isFiniteMeasure_map μM (vanishCloseGapRescale hf₀)
    exact vanishCloseGap_ae_compared L hB hf (vanishCloseGap_ae_of_faceCovariance (V := V) hVs
      hper' hs hh hsmall hc hcoercive hcov)

end NLW

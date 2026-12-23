module

public import NLW.Acoustic.VanishCloseGapExtractionFace

import all NLW.Acoustic.VanishCloseGapExtraction
import all NLW.Acoustic.VanishCloseGapExtractionWeak
import all NLW.Acoustic.VanishCloseGapExtractionFace
import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Gap nullity from the covariance above a positive frequency

Section 8.5: the paper fixes `k₀ > 0` and uses a high frequency cutoff `Π₁` equal to one for `k ≥ k₀
/ 3`. The pair `(Op(λ_b) Π₁ w, Π₁ D w)` satisfies (8.18) with an error which vanishes only after
localization in `k ≥ k₀`, so Lemma 8.9 is available for tests supported at frequencies above `k₀`,
and for these only.

* `VanishClosePositiveSlotCovariance`: the finite-scale covariance for tests
  supported at magnitude slots in `[a₀, 1)`.
* `VanishCloseGapFastExtraction.faceCovariance_restrict`: the frozen covariance of
  the sign measures restricted to slots above `a₁ > a₀`.
* `exists_vanishClosePositive_windows`: the zero-mass condition on all windows of (2.20). The first
  window starts at a frequency at least `1 / 3`, so the covariance is needed only above a positive
  slot which depends on the metrics.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set WithLp
open scoped ComplexOrder ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise NNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CMat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- Lemmas 8.8 and 8.9: the finite-scale covariance for tests supported at magnitude slots in `[a₀,
1)`. For `a₀ > 0` the cutoff `Π₁` of the paper can be chosen equal to one on the support of all
these tests. -/
@[expose] def VanishClosePositiveSlotCovariance (V : C(ℝ, ℝ)) {outer : ℝ} (ho : 0 < outer)
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (phase : ℕ → ℝ → WeylPhaseAmbient)
    (H : ℕ → ℝ → ℝ) (θ : ℕ → ℝ → Circle) (Z Y : ℕ → ST → ℂ) (f r : (Carrier outer) → ℝ)
    (a₀ : ℝ) : Prop :=
  ∀ (φ : WeylTestAmbient → ℝ) (a b : ℝ) (R : ℝ → CMat), a₀ ≤ a → 0 < a → b < 1 →
    ContDiff ℝ ∞ φ → (∀ x, φ x ≠ 0 → x.2.2.2.1 ∈ Icc a b) → ContDiff ℝ ∞ R →
    Periodic R (2 * Real.pi) → (∀ t, (R t).IsHermitian) → ∀ ε > (0 : ℝ),
    ∃ g s : WeylTestAmbient → ℝ,
      ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ s ∧ (∀ x, 0 < g x) ∧
      (∀ x : Carrier outer, |g x - f x| ≤ ε ∧ |s x - r x| ≤ ε) ∧
      ∀ᶠ n in atTop, |evaluatedFastWeylMatrixPairing (volume : Measure ℝ) B
        (graphSourceCutoff ho (lt_add_one outer))
        (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) (vanishCloseGapSymbol V g s φ R)
        (θ n) (phase n) (H n) (fun a ↦ max 1 (Real.log (1 / H n a))) (Z n) (Y n)| ≤ ε

/-- Raising the lowest slot weakens the finite-scale covariance. -/
theorem VanishClosePositiveSlotCovariance.mono {V : C(ℝ, ℝ)} {outer : ℝ} {ho : 0 < outer}
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {phase : ℕ → ℝ → WeylPhaseAmbient}
    {H : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → Circle} {Z Y : ℕ → ST → ℂ} {f r : (Carrier outer) → ℝ}
    {a₀ a₁ : ℝ} (h : VanishClosePositiveSlotCovariance V ho B phase H θ Z Y f r a₀)
    (ha : a₀ ≤ a₁) : VanishClosePositiveSlotCovariance V ho B phase H θ Z Y f r a₁ :=
  fun φ a b R ha₁ ↦ h φ a b R (ha.trans ha₁)

/-- (8.24): the passage to the limit for one fixed test. Only the finite-scale pairings of this test
are used. -/
theorem VanishCloseGapFastExtraction.integral_symbol_eq_zero_of_test {outer : ℝ} {ho : 0 < outer}
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {phase : ℕ → ℝ → WeylPhaseAmbient}
    {H : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → Circle} {Z Y : ℕ → ST → ℂ} {μ : Fin 4 → Measure (Carrier outer)}
    (E : VanishCloseGapFastExtraction ho B phase H θ Z Y μ)
    {V : C(ℝ, ℝ)} (hV : Periodic V (2 * Real.pi)) {f r : (Carrier outer) → ℝ}
    (hf : Continuous f) (hf₀ : ∀ x, 0 < f x) (hr : Continuous r)
    {φ : WeylTestAmbient → ℝ} {a b : ℝ} {R : ℝ → CMat} (ha : 0 < a) (hb : b < 1)
    (hφ : ContDiff ℝ ∞ φ) (hs : ∀ x, φ x ≠ 0 → x.2.2.2.1 ∈ Icc a b) (hR : ContDiff ℝ ∞ R)
    (hper : Periodic R (2 * Real.pi))
    (h : ∀ ε > (0 : ℝ), ∃ g s : WeylTestAmbient → ℝ,
      ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ s ∧ (∀ x, 0 < g x) ∧
      (∀ x : Carrier outer, |g x - f x| ≤ ε ∧ |s x - r x| ≤ ε) ∧
      ∀ᶠ n in atTop, |evaluatedFastWeylMatrixPairing (volume : Measure ℝ) B
        (graphSourceCutoff ho (lt_add_one outer))
        (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) (vanishCloseGapSymbol V g s φ R)
        (θ n) (phase n) (H n) (fun a ↦ max 1 (Real.log (1 / H n a))) (Z n) (Y n)| ≤ ε) :
    weylMatrixMeasureTraceIntegral E.ν (fun z ↦ φ z.2 •
      vanishCloseGapMatrix V R (r z.2) (f z.2 * graphJoinCompactMagnitude z.2.val) z.1) = 0 := by
  have := E.isFiniteMeasure
  by_cases hab : a ≤ b
  swap
  · have hz (x : WeylTestAmbient) : φ x = 0 := by
      by_contra h
      exact hab ((hs x h).1.trans (hs x h).2)
    simp [weylMatrixMeasureTraceIntegral, hz]
  let ε (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
  have hε (m : ℕ) : 0 < ε m := by positivity
  have hεt : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose g s hg hs' hg₀ happ hev using fun m ↦ h (ε m) (hε m)
  let I (m : ℕ) : ℝ := weylMatrixMeasureTraceIntegral E.ν
    (fun z : Circle × Carrier outer ↦ vanishCloseGapSymbol V (g m) (s m) φ R (z.1, z.2))
  have hI (m : ℕ) : |I m| ≤ ε m := by
    have hprobe := vanishCloseGapSymbol_probe hV (hg m) (hg₀ m) (hs' m) ha hb hφ hs hR hper
    have hlim := tendsto_evaluatedFastWeylMatrixPairing E.ν
      (vanishCloseGapSymbol V (g m) (s m) φ R) fun j ↦
        E.tendsto_pairing j _ (hprobe j).1 (hprobe j).2.1 fun k _ ↦ (hprobe j).2.2 k
    exact le_of_tendsto hlim.abs (E.strictMono.tendsto_atTop.eventually (hev m))
  have hI₀ : Tendsto I atTop (𝓝 0) := squeeze_zero_norm hI hεt
  obtain ⟨k, hk, hkm⟩ := exists_vanishCloseGap_magnitude (outer := outer) ha hab hb
  obtain ⟨c, hc, hcf⟩ := exists_vanishCloseGap_pos_lower hf hf₀
  obtain ⟨Cf, hCf⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨Cr, hCr⟩ := isCompact_univ.exists_bound_of_continuousOn hr.continuousOn
  let M (w : ℝ × ℝ × (Circle × Carrier outer)) : CMat := φ w.2.2.2.val •
    vanishCloseGapMatrix V R w.2.1 (max w.1 (c / 2) * k w.2.2.2) w.2.2.1
  have hM : Continuous M := by
    refine (hφ.continuous.comp (continuous_subtypeVal.comp
      (continuous_snd.comp (continuous_snd.comp continuous_snd)))).smul
      (continuous_vanishCloseGapMatrix hV hR hper (continuous_fst.comp continuous_snd)
        ((continuous_fst.max continuous_const).mul (k.continuous.comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd)))) (fun w ↦ ?_)
        (continuous_fst.comp (continuous_snd.comp continuous_snd)))
    exact (mul_pos ((half_pos hc).trans_le (le_max_right _ _)) (hk _)).ne'
  have hMeq {x y : ℝ} (hx : c / 2 ≤ x) (z : Circle × Carrier outer) :
      M (x, y, z) = φ z.2 • vanishCloseGapMatrix V R y (x * graphJoinCompactMagnitude z.2.val) z.1 := by
    change φ z.2 • vanishCloseGapMatrix V R y (max x (c / 2) * k z.2) z.1 = _
    rw [max_eq_left hx]
    by_cases hz : φ z.2 = 0
    · rw [hz, zero_smul, zero_smul]
    · rw [hkm _ (hs _ hz)]
  have hsmall : ∀ᶠ m in atTop, ε m ≤ min (c / 2) 1 :=
    hεt.eventually (eventually_le_nhds (lt_min (half_pos hc) one_pos))
  have hge {m : ℕ} (hm : ε m ≤ min (c / 2) 1) (x : Carrier outer) : c / 2 ≤ g m x := by
    have h₁ := (abs_le.mp (happ m x).1).1
    linarith [hcf x, hm.trans (min_le_left _ _)]
  let K : Set (ℝ × ℝ × (Circle × Carrier outer)) :=
    Icc (-(Cf + 1)) (Cf + 1) ×ˢ (Icc (-(Cr + 1)) (Cr + 1) ×ˢ univ)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_univ)
  have hlim (j : Fin 4) : Tendsto (fun m ↦ ∫ z : Circle × Carrier outer,
      vanishCloseGapProbe j (vanishCloseGapSymbol V (g m) (s m) φ R (z.1, z.2)) ∂E.ν j) atTop
      (𝓝 (∫ z : Circle × Carrier outer, vanishCloseGapProbe j (φ z.2 •
        vanishCloseGapMatrix V R (r z.2) (f z.2 * graphJoinCompactMagnitude z.2.val) z.1)
          ∂E.ν j)) := by
    have hP : Continuous fun w ↦ vanishCloseGapProbe j (M w) :=
      (vanishCloseGapProbe j).continuous.comp hM
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hP.continuousOn
    have hval (m : ℕ) (hm : ε m ≤ min (c / 2) 1) (z : Circle × Carrier outer) :
        vanishCloseGapSymbol V (g m) (s m) φ R (z.1, z.2) = M (g m z.2, s m z.2, z) :=
      (hMeq (hge hm z.2) z).symm
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C) ?_ ?_
      (integrable_const C) (.of_forall fun z ↦ ?_)
    · filter_upwards [hsmall] with m hm
      simp only [hval m hm]
      exact (hP.comp (((hg m).continuous.comp (continuous_subtypeVal.comp continuous_snd)).prodMk
        (((hs' m).continuous.comp (continuous_subtypeVal.comp continuous_snd)).prodMk
          continuous_id))).aestronglyMeasurable
    · filter_upwards [hsmall] with m hm
      refine .of_forall fun z ↦ ?_
      rw [hval m hm]
      have hm₁ : ε m ≤ 1 := hm.trans (min_le_right _ _)
      have h₁ := abs_le.mp (happ m z.2).1
      have h₂ := abs_le.mp (happ m z.2).2
      have h₃ := abs_le.mp (hCf z.2 (mem_univ _))
      have h₄ := abs_le.mp (hCr z.2 (mem_univ _))
      refine hC _ ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, mem_univ _⟩ <;>
        linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2]
    · rw [← hMeq ((half_le_self hc.le).trans (hcf z.2)) z]
      have hgz : Tendsto (fun m ↦ g m z.2) atTop (𝓝 (f z.2)) :=
        tendsto_iff_norm_sub_tendsto_zero.mpr
          (squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ (happ m z.2).1) hεt)
      have hsz : Tendsto (fun m ↦ s m z.2) atTop (𝓝 (r z.2)) :=
        tendsto_iff_norm_sub_tendsto_zero.mpr
          (squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ (happ m z.2).2) hεt)
      refine ((hP.tendsto (f z.2, r z.2, z)).comp
        (hgz.prodMk_nhds (hsz.prodMk_nhds tendsto_const_nhds))).congr' ?_
      filter_upwards [hsmall] with m hm
      rw [hval m hm]
      rfl
  exact tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun j _ ↦ hlim j) hI₀

section Restrict

variable {outer : ℝ}

/-- The part of the carrier with magnitude slot at least `a`. -/
@[expose] def vanishClosePositiveSlots (outer a : ℝ) : Set (Carrier outer) :=
  {x | a ≤ x.val.2.2.2.1}

theorem isClosed_vanishClosePositiveSlots (outer a : ℝ) :
    IsClosed (vanishClosePositiveSlots outer a) :=
  isClosed_le continuous_const continuous_carrier_u

/-- The weak frozen equation for tests supported above the slot `a₀` holds for all tests
after restriction of the measures to a higher closed range of slots. The weight depends
only on the slow variables, so it passes through the equation. -/
private theorem vanishClosePositive_weak_restrict {V : C(ℝ, ℝ)}
    (hV : Periodic V (2 * Real.pi))
    {ν : Fin 4 → Measure (Circle × Carrier outer)} [∀ j, IsFiniteMeasure (ν j)]
    {f r : (Carrier outer) → ℝ} (hf : Continuous f) (hf₀ : ∀ x, 0 < f x) (hr : Continuous r)
    {a₀ a₁ : ℝ} (h₀ : 0 < a₀) (h₁ : a₀ < a₁)
    (h : ∀ (φ : WeylTestAmbient → ℝ) (a b : ℝ) (R : ℝ → CMat), a₀ ≤ a → 0 < a → b < 1 →
      ContDiff ℝ ∞ φ → (∀ x, φ x ≠ 0 → x.2.2.2.1 ∈ Icc a b) → ContDiff ℝ ∞ R →
      Periodic R (2 * Real.pi) → (∀ t, (R t).IsHermitian) →
      weylMatrixMeasureTraceIntegral ν (fun z ↦ φ z.2 • vanishCloseGapMatrix V R (r z.2)
        (f z.2 * graphJoinCompactMagnitude z.2.val) z.1) = 0)
    (φ : WeylTestAmbient → ℝ) (a b : ℝ) (R : ℝ → CMat) (hb : b < 1)
    (hφ : ContDiff ℝ ∞ φ) (hs : ∀ x, φ x ≠ 0 → x.2.2.2.1 ∈ Icc a b) (hR : ContDiff ℝ ∞ R)
    (hper : Periodic R (2 * Real.pi)) (hherm : ∀ t, (R t).IsHermitian) :
    weylMatrixMeasureTraceIntegral
      (fun j ↦ (ν j).restrict (Prod.snd ⁻¹' vanishClosePositiveSlots outer a₁))
      (fun z ↦ φ z.2 • vanishCloseGapMatrix V R (r z.2)
        (f z.2 * graphJoinCompactMagnitude z.2.val) z.1) = 0 := by
  let S := vanishClosePositiveSlots outer a₁
  have hS : IsClosed S := isClosed_vanishClosePositiveSlots outer a₁
  have hSm : MeasurableSet (Prod.snd ⁻¹' S : Set (Circle × Carrier outer)) :=
    measurable_snd hS.measurableSet
  let M (z : Circle × Carrier outer) : CMat :=
    vanishCloseGapMatrix V R (r z.2) (f z.2 * graphJoinCompactMagnitude z.2.val) z.1
  by_cases hab : a₁ ≤ b
  swap
  · change (∑ j, ∫ z in Prod.snd ⁻¹' S, vanishCloseGapProbe j (φ z.2 • M z) ∂ν j) = 0
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
    have hz₀ : φ z.2.val = 0 := by
      by_contra hne
      exact hab (le_trans hz (hs _ hne).2)
    rw [hz₀, zero_smul, map_zero]
  obtain ⟨d, hd, hd₀, hd₁⟩ : ∃ d : ℝ, 0 < d ∧ a₀ ≤ a₁ - 2 * d ∧ b + 2 * d < 1 := by
    have hm : 0 < min (a₁ - a₀) (1 - b) := lt_min (by linarith) (by linarith)
    exact ⟨min (a₁ - a₀) (1 - b) / 3, by linarith, by linarith [min_le_left (a₁ - a₀) (1 - b)],
      by linarith [min_le_right (a₁ - a₀) (1 - b)]⟩
  let χ : ContDiffBump ((a₁ + b) / 2) :=
    ⟨(b - a₁) / 2 + d, (b - a₁) / 2 + 2 * d, by linarith, by linarith⟩
  have hχ₁ (u : ℝ) (hu : u ∈ Icc a₁ b) : χ u = 1 := by
    apply χ.one_of_mem_closedBall
    rw [mem_closedBall, Real.dist_eq, abs_le]
    change -((b - a₁) / 2 + d) ≤ _ ∧ _ ≤ (b - a₁) / 2 + d
    constructor <;> linarith [hu.1, hu.2]
  have hχ₀ (u : ℝ) (hu : χ u ≠ 0) : u ∈ Icc (a₁ - 2 * d) (b + 2 * d) := by
    have hm : u ∈ Function.support χ := hu
    rw [χ.support_eq, mem_ball, Real.dist_eq, abs_lt] at hm
    have h1 : -((b - a₁) / 2 + 2 * d) < u - (a₁ + b) / 2 := hm.1
    have h2 : u - (a₁ + b) / 2 < (b - a₁) / 2 + 2 * d := hm.2
    constructor <;> linarith
  have ha' : 0 < a₁ - 2 * d := h₀.trans_le hd₀
  let g (j : Fin 4) : C(Circle × Carrier outer, ℝ) :=
    ⟨fun z ↦ vanishCloseGapProbe j (χ z.2.val.2.2.2.1 • M z),
      (vanishCloseGapProbe j).continuous.comp (continuous_vanishCloseGap_weighted hV hR hper hf
        hf₀ hr (χ.continuous.comp continuous_carrier_u) ha' hd₁ fun x hx ↦ hχ₀ _ hx)⟩
  have hg (w : C(Carrier outer, ℝ)) : ∑ j, ∫ z, w z.2 * g j z ∂ν j = 0 := by
    refine vanishCloseGap_extend_smooth ν g (fun ψ hψ ↦ ?_) w
    have hψs : ContDiff ℝ ∞ fun x : WeylTestAmbient ↦ ψ x * χ x.2.2.2.1 :=
      hψ.mul (χ.contDiff.comp (contDiff_fst.comp (contDiff_snd.comp
        (contDiff_snd.comp contDiff_snd))))
    refine Eq.trans ?_ (h (fun x ↦ ψ x * χ x.2.2.2.1) (a₁ - 2 * d) (b + 2 * d) R hd₀ ha' hd₁ hψs
      (fun x hx ↦ hχ₀ _ (right_ne_zero_of_mul hx)) hR hper hherm)
    unfold weylMatrixMeasureTraceIntegral
    refine Finset.sum_congr rfl fun j _ ↦ integral_congr_ae (.of_forall fun z ↦ ?_)
    change ψ z.2.val * vanishCloseGapProbe j (χ z.2.val.2.2.2.1 • M z) =
      vanishCloseGapProbe j ((ψ z.2.val * χ z.2.val.2.2.2.1) • M z)
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
  let e : Circle × S → Circle × Carrier outer := Prod.map id Subtype.val
  have hemb : MeasurableEmbedding e :=
    MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtypeVal hS.measurableSet)
  have hrange : range e = Prod.snd ⁻¹' S := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact y.2.property
    · intro hz
      exact ⟨(z.1, ⟨z.2, hz⟩), rfl⟩
  have hz := vanishCloseGap_restrict_closed ν g hg hS
    ⟨fun x : S ↦ φ x.val.val, hφ.continuous.comp (continuous_subtypeVal.comp continuous_subtypeVal)⟩
  refine Eq.trans ?_ hz
  change (∑ j, ∫ z in Prod.snd ⁻¹' S, vanishCloseGapProbe j (φ z.2 • M z) ∂ν j) = _
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← hrange, ← hemb.map_comap, hemb.integral_map]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  change vanishCloseGapProbe j (φ y.2.val.val • M (y.1, y.2.val)) = φ y.2.val.val *
    vanishCloseGapProbe j (χ y.2.val.val.2.2.2.1 • M (y.1, y.2.val))
  by_cases hy : φ y.2.val.val = 0
  · rw [hy, zero_smul, zero_mul, map_zero]
  · rw [hχ₁ _ ⟨y.2.property, (hs _ hy).2⟩, one_smul, map_smul, smul_eq_mul]

/-- (8.24): the finite-scale covariance above the slot `a₀` gives the frozen covariance of the
rescaled measures restricted to slots above `a₁`. The measures need only be dominated by the slow
marginals of the trace. -/
theorem VanishCloseGapFastExtraction.faceCovariance_restrict {ho : 0 < outer}
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {phase : ℕ → ℝ → WeylPhaseAmbient}
    {H : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → Circle} {Z Y : ℕ → ST → ℂ} {μ : Fin 4 → Measure (Carrier outer)}
    (E : VanishCloseGapFastExtraction ho B phase H θ Z Y μ)
    {V : C(ℝ, ℝ)} (hV : Periodic V (2 * Real.pi)) {f r : (Carrier outer) → ℝ}
    (hf : Continuous f) (hf₀ : ∀ x, 0 < f x) (hr : Continuous r) (hr₀ : ∀ x, 0 < r x)
    (hrT : ∀ x, r (vanishCloseGapRescale hf₀ x) = r x) {a₀ a₁ : ℝ} (h₀ : 0 < a₀) (h₁ : a₀ < a₁)
    (h : VanishClosePositiveSlotCovariance V ho B phase H θ Z Y f r a₀)
    {p m : Measure (Carrier outer)} {c : ℝ≥0} (hdom : p + m ≤ c • (μ 0 + μ 1))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    VanishCloseGapFaceCovariance V hV
      ((p.restrict (vanishClosePositiveSlots outer a₁)).map (vanishCloseGapRescale hf₀))
      ((m.restrict (vanishClosePositiveSlots outer a₁)).map (vanishCloseGapRescale hf₀)) a b := by
  have := E.isFiniteMeasure
  let S := vanishClosePositiveSlots outer a₁
  have hS : MeasurableSet S := (isClosed_vanishClosePositiveSlots outer a₁).measurableSet
  have hSm : MeasurableSet (Prod.snd ⁻¹' S : Set (Circle × Carrier outer)) := measurable_snd hS
  let ν' (j : Fin 4) : Measure (Circle × Carrier outer) := (E.ν j).restrict (Prod.snd ⁻¹' S)
  let T := vanishCloseGapRescale hf₀
  have hT : Measurable T := (continuous_vanishCloseGapRescale hf hf₀).measurable
  have hP : Measurable (Prod.map id T : (Circle × Carrier outer) → (Circle × Carrier outer)) :=
    measurable_id.prodMap hT
  refine vanishCloseGapFaceCovariance_of_weak hV ha hab
    (ν := fun j ↦ (ν' j).map (Prod.map id T)) (fun s hs ↦ ?_) ⟨r, hr⟩ hr₀
    (vanishCloseGap_weak_map hV hf hf₀ hr hrT fun φ a b R _ hb hφ hs hR hper hherm ↦
      vanishClosePositive_weak_restrict hV hf hf₀ hr h₀ h₁
        (fun φ a b R ha₀ ha hb hφ hs hR hper hherm ↦
          E.integral_symbol_eq_zero_of_test hV hf hf₀ hr ha hb hφ hs hR hper
            (h φ a b R ha₀ ha hb hφ hs hR hper hherm)) φ a b R hb hφ hs hR hper hherm)
    (c := c) ?_
  · have he : weylMatrixMeasure (fun j ↦ (ν' j).map (Prod.map id T)) s =
        weylMatrixMeasure E.ν (Prod.map id T ⁻¹' s ∩ Prod.snd ⁻¹' S) := by
      unfold weylMatrixMeasure
      congr 1
      funext j
      rw [map_measureReal_apply hP hs, measureReal_restrict_apply (hP hs)]
    rw [he]
    exact E.posSemidef _ ((hP hs).inter hSm)
  · have hj (j : Fin 4) : ((ν' j).map (Prod.map id T)).map Prod.snd =
        ((μ j).restrict S).map T := by
      rw [Measure.map_map measurable_snd hP, ← E.map_snd j, Measure.restrict_map measurable_snd hS,
        Measure.map_map hT measurable_snd]
      rfl
    rw [hj, hj, ← Measure.map_add _ _ hT, ← Measure.map_add _ _ hT, ← Measure.restrict_add,
      ← Measure.restrict_add]
    refine Measure.le_iff.mpr fun s hs ↦ ?_
    rw [Measure.map_apply hT hs, smul_apply, Measure.map_apply hT hs,
      Measure.restrict_apply (hT hs), Measure.restrict_apply (hT hs)]
    exact hdom _

end Restrict

/-- Step 3 of the proof of Lemma 8.10, with the windows of (2.20): the zero-mass condition of
`GraphJoinPlateauSignGapFaceData` on all windows needs the finite-scale covariance only above a
positive slot `a₀`, which depends on the frozen metric and on the comparison metric but not on the
extraction. The sign measures need only be dominated by the trace of the extracted matrix. -/
theorem exists_vanishClosePositive_windows :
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
            {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ},
            Continuous Bcomp → 0 < κ →
            (∀ q ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (q, y) x)) →
            ∃ a₀ ∈ Ioo (0 : ℝ) 1, ∀ {phase : ℕ → ℝ → WeylPhaseAmbient} {H : ℕ → ℝ → ℝ}
              {θ : ℕ → ℝ → Circle} {Z Y : ℕ → ST → ℂ} {μ : Fin 4 → Measure (Carrier outer)}
              (_ : VanishCloseGapFastExtraction ho Bcomp phase H θ Z Y μ)
              {r : (Carrier outer) → ℝ} {μP μM : Measure (Carrier outer)}
              [IsFiniteMeasure μP] [IsFiniteMeasure μM] {c : ℝ≥0},
              (r = (fun _ ↦ 1) ∨ r = vanishCloseGapMetricRatio L) →
              VanishClosePositiveSlotCovariance V ho Bcomp phase H θ Z Y
                (vanishCloseGapFrequencyRatio L Bcomp) r a₀ →
              μP + μM ≤ c • (μ 0 + μ 1) →
              ∀ j, ∀ᵐ x ∂(μP.map (vanishCloseRescale L Bcomp) +
                  μM.map (vanishCloseRescale L Bcomp)),
                x ∈ graphJoinFiniteLogFace outer →
                  2 * w j ≤ |graphJoinCompactMagnitude x.val - n j| := by
  obtain ⟨M, hM, p₀, hp₀, hwin⟩ := exists_vanishCloseGap_windows
  refine ⟨M, hM, p₀, hp₀, ?_⟩
  intro p P v hp hpp hP hv hP₀ hv₀ hleast hVc V
  obtain ⟨hper, hVs, n, w, hw, hw4, hwn, hmono, hunb, hn₀, hratio, hco⟩ :=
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
  intro outer ho L Bcomp κ hB hκ hell
  have hf : Continuous (vanishCloseGapFrequencyRatio L Bcomp) :=
    continuous_const.mul (continuous_vanishCloseFactor_carrier L hB hκ hell)
  have hf₀ := vanishCloseGapFrequencyRatio_pos L (Bcomp := Bcomp)
  obtain ⟨F, hF⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  let D : ℝ := 3 * (|F| + 1) + 1
  have hD : 1 < D := by
    change 1 < 3 * (|F| + 1) + 1
    linarith [abs_nonneg F]
  have hD₀ : 0 < D := zero_lt_one.trans hD
  have ha₁ : 1 / D < 1 := (div_lt_one hD₀).mpr hD
  have ha₀ : 0 < 1 / (2 * D) := by positivity
  have ha₀₁ : 1 / (2 * D) < 1 / D := one_div_lt_one_div_of_lt hD₀ (by linarith)
  refine ⟨1 / (2 * D), ⟨ha₀, ha₀₁.trans ha₁⟩, ?_⟩
  intro phase H θ Z Y μ E r μP μM _ _ c hr hpre hdom j
  obtain ⟨s, h, c', hs, hh, hsmall, hc, hcoercive⟩ := hco j
  have hrc : Continuous r ∧ (∀ x, 0 < r x) ∧ ∀ x, r (vanishCloseGapRescale hf₀ x) = r x := by
    rcases hr with rfl | rfl
    · exact ⟨continuous_const, fun _ ↦ one_pos, fun _ ↦ rfl⟩
    · exact ⟨continuous_vanishCloseGapMetricRatio L, vanishCloseGapMetricRatio_pos L,
        vanishCloseGapMetricRatio_rescale L hf₀⟩
  let S := vanishClosePositiveSlots outer (1 / D)
  have hS : MeasurableSet S := (isClosed_vanishClosePositiveSlots outer (1 / D)).measurableSet
  have hcov := E.faceCovariance_restrict hV hf hf₀ hrc.1 hrc.2.1 hrc.2.2 ha₀ ha₀₁ hpre hdom
    (a := n j - 2 * w j) (b := n j + 2 * w j) (by linarith [hw j, hw4 j]) (by linarith [hw j])
  have := Measure.isFiniteMeasure_map (μP.restrict S) (vanishCloseGapRescale hf₀)
  have := Measure.isFiniteMeasure_map (μM.restrict S) (vanishCloseGapRescale hf₀)
  have hnull := vanishCloseGap_ae_compared L hB hf (vanishCloseGap_ae_of_faceCovariance (V := V) hVs
    hper' hs hh hsmall hc hcoercive hcov)
  have hR := measurable_vanishCloseRescale L hB
  have hms : MeasurableSet {x : Carrier outer | x ∈ graphJoinFiniteLogFace outer →
      2 * (w j / (2 * Real.pi)) ≤ |graphJoinCompactMagnitude x.val - n j / (2 * Real.pi)|} := by
    refine measurableSet_graphJoinFiniteLogFace.imp (measurableSet_le measurable_const ?_)
    exact continuous_abs.measurable.comp
      ((measurable_graphJoinCompactMagnitude.comp measurable_subtypeVal).sub measurable_const)
  rw [← Measure.map_add _ _ hR, ae_map_iff hR.aemeasurable hms, ← Measure.restrict_add,
    ae_restrict_iff' hS] at hnull
  rw [← Measure.map_add _ _ hR, ae_map_iff hR.aemeasurable hms]
  filter_upwards [hnull] with x hx hface
  by_cases hxS : x ∈ S
  · exact hx hxS hface
  · have hx₀ : x ∈ graphJoinFiniteLogFace outer :=
      (vanishCloseGapRescale_mem_finiteLogFace
        (f := fun x : Carrier outer ↦ vanishCloseFactor L Bcomp x.val)
        (fun x ↦ vanishCloseFactor_pos L Bcomp x.val) x).mp hface
    rw [graphJoinCompactMagnitude_vanishCloseRescale L Bcomp hx₀.2]
    have hu : x.val.2.2.2.1 < 1 / D := not_le.mp hxS
    have hu₀ := (vanishCloseGap_carrier_u x).1
    have hfx : vanishCloseGapFrequencyRatio L Bcomp x ≤ |F| :=
      (le_abs_self _).trans ((hF x (mem_univ _)).trans (le_abs_self F))
    have hk₀ : 0 ≤ graphJoinCompactMagnitude x.val :=
      div_nonneg hu₀ (sub_nonneg.mpr (hu.trans ha₁).le)
    have hk : graphJoinCompactMagnitude x.val ≤ 1 / (3 * (|F| + 1)) := by
      have hF₁ : 0 < 3 * (|F| + 1) := by positivity
      have hu' : x.val.2.2.2.1 * D < 1 := (lt_div_iff₀ hD₀).mp hu
      change x.val.2.2.2.1 / (1 - x.val.2.2.2.1) ≤ _
      rw [div_le_div_iff₀ (sub_pos.mpr (hu.trans ha₁)) hF₁]
      change x.val.2.2.2.1 * (3 * (|F| + 1) + 1) < 1 at hu'
      linarith
    have hfk : vanishCloseGapFrequencyRatio L Bcomp x * graphJoinCompactMagnitude x.val ≤ 1 / 3 := by
      refine (mul_le_mul hfx hk hk₀ (abs_nonneg F)).trans ?_
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [abs_nonneg F]
    have hnj : 2 / 3 ≤ n j := hn₀.1.trans (hmono (Nat.zero_le j))
    have he : vanishCloseFactor L Bcomp x.val * graphJoinCompactMagnitude x.val -
        n j / (2 * Real.pi) = (vanishCloseGapFrequencyRatio L Bcomp x *
          graphJoinCompactMagnitude x.val - n j) / (2 * Real.pi) := by
      unfold vanishCloseGapFrequencyRatio
      field_simp
    rw [he, abs_div, abs_of_pos hπ, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hπ.le
    rw [abs_sub_comm]
    exact (by linarith [hw4 j] : 2 * w j ≤ n j - vanishCloseGapFrequencyRatio L Bcomp x *
      graphJoinCompactMagnitude x.val).trans (le_abs_self _)

end NLW

module

public import NLW.Acoustic.VanishCloseLowPreMetricExtraction
public import NLW.Acoustic.VanishCloseLowLimitFace

import all NLW.Scalar.AdjointCoercivity

/-! # The low measures in the frozen metric

(8.17) and Lemma 8.11. The fast-angle limits of the two low fields are constructed for a metric with
eight derivatives, as the frozen graph metric. The position measure is given in a smooth comparison
metric, as in `GraphJoinPlateauComparedFace`, and enters through its image under the change of the
magnitude slots.

* `exists_vanishCloseGapFastExtraction_of_forward_metric`: the extraction of the two low fields.
* `exists_nonempty_vanishCloseLowFast_of_forward_metric`: the fast-angle limits of the low system.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ComplexOrder ContDiff FourierTransform InnerProductSpace SchwartzMap Topology

namespace NLW

local notation "Metric₃" => (WeylPhaseAmbient × Space → Space →L[ℝ] Space)
local notation "Ray" => (Fin 11 → ℝ)
local notation "ST" => ℝ × Space
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

section Push

variable {outer : ℝ} {B Bc : Metric₃}

/-- The support properties of a measure on the carrier pass to its image. -/
private theorem lowPre_ae_map {μ : Measure (Carrier outer)} (hB : Continuous B)
    (hBc : Continuous Bc) (hdir : ∀ᵐ x ∂μ, ‖x.val.2.2.1‖ = 1)
    (hface : ∀ᵐ x ∂μ, x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1) :
    (∀ᵐ x ∂μ.map (lowPreCarrierMap B Bc), ‖x.val.2.2.1‖ = 1) ∧
      ∀ᵐ x ∂μ.map (lowPreCarrierMap B Bc), x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1 := by
  have hT : Measurable (lowPreCarrierMap (outer := outer) B Bc) :=
    measurable_lowPreCarrierMap hB hBc
  constructor
  · refine (ae_map_iff hT.aemeasurable (measurableSet_eq_fun ?_ measurable_const)).2 hdir
    exact (continuous_snd.snd.fst.comp continuous_subtypeVal).norm.measurable
  · refine (ae_map_iff hT.aemeasurable ?_).2 (hface.mono fun x hx ↦ lowPreCarrierMap_faces B Bc hx)
    exact (measurableSet_eq_fun (continuous_snd.snd.snd.snd.comp continuous_subtypeVal).measurable
      measurable_const).union (measurableSet_eq_fun
        (continuous_snd.snd.snd.fst.comp continuous_subtypeVal).measurable measurable_const)

private theorem lowPre_ae_map_ball {μ : Measure (Carrier outer)} (hB : Continuous B)
    (hBc : Continuous Bc) (hball : ∀ᵐ x ∂μ, ‖x.val.2.1‖ ≤ outer) :
    ∀ᵐ x ∂μ.map (lowPreCarrierMap B Bc), ‖x.val.2.1‖ ≤ outer := by
  refine (ae_map_iff (measurable_lowPreCarrierMap hB hBc).aemeasurable
    (measurableSet_le ?_ measurable_const)).2 hball
  exact (continuous_snd.fst.comp continuous_subtypeVal).norm.measurable

end Push

/-- Lemma 8.11: two forward fields which escape bounded frequencies and are localized in the ball of
the tests have an extraction with the fast angle in a metric with eight derivatives, with the
support properties of the low window. -/
theorem exists_vanishCloseGapFastExtraction_of_forward_metric {outer : ℝ} {ho : 0 < outer}
    {B : Metric₃} {B₀ : Space →L[ℝ] Space} {phase : ℕ → ℝ → WeylPhaseAmbient} {k : ℕ → ℝ} {δ : ℝ}
    {θ : ℕ → ℝ → Circle} {Yp Ym : ℕ → ST → ℂ} {R c : ℝ} (hc : 0 < c) (hB : ContDiff ℝ 8 B)
    (hExt : ∀ p y, R ≤ ‖y‖ → B (p, y) = B₀)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y x, c * ‖x‖ ^ 2 ≤ inner ℝ x (B (p, y) x))
    (hp : ∀ n, Measurable (phase n)) (hpA : ∀ n a, phase n a ∈ weylPhaseTorus)
    (hk : ∀ n, 0 < k n) (hk₀ : Tendsto k atTop (𝓝 0)) (hδ : 0 ≤ δ)
    (hθ : ∀ n, Measurable (θ n)) (hpm : ∀ n, Measurable (Yp n)) (hmm : ∀ n, Measurable (Ym n))
    (hp₀ : ∀ n t, t < 0 → ∀ ξ, Yp n (t, ξ) = 0) (hm₀ : ∀ n t, t < 0 → ∀ ξ, Ym n (t, ξ) = 0)
    (hpe : free_of_bounded_frequencies MST Yp) (hme : free_of_bounded_frequencies MST Ym)
    (hloc : ∀ κ : 𝓢(Space, ℂ), (∀ x ∈ ball (0 : Space) outer, κ x = 1) →
      Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral volume
        (fun w : ℝ × Space × Space ↦ 𝓕 (κ : Space → ℂ) w.2.1) (Yp n) - Yp n) 2 MST) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral volume
        (fun w : ℝ × Space × Space ↦ 𝓕 (κ : Space → ℂ) w.2.1) (Ym n) - Ym n) 2 MST)
          atTop (𝓝 0)) :
    ∃ (μ : Fin 4 → Measure (Carrier outer)) (_ : VanishCloseGapFastExtraction ho B phase
        (fun n ↦ carrierScale (k n) δ) θ Yp Ym μ),
      (∀ j, ∀ᵐ x ∂μ j, ‖x.val.2.2.1‖ = 1) ∧ (∀ j, ∀ᵐ x ∂μ j, ‖x.val.2.1‖ ≤ outer) ∧
        ∀ j, ∀ᵐ x ∂μ j, x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1 := by
  let Bc : Metric₃ := fun _ ↦ ContinuousLinearMap.id ℝ Space
  have hBc : ContDiff ℝ ∞ Bc := contDiff_const
  have hEllc : ∀ p ∈ weylPhaseTorus, ∀ y x, (1 : ℝ) * ‖x‖ ^ 2 ≤ inner ℝ x (Bc (p, y) x) :=
    fun p _ y x ↦ by
      change 1 * ‖x‖ ^ 2 ≤ inner ℝ x x
      rw [real_inner_self_eq_norm_sq, one_mul]
  obtain ⟨μ, F, hdir, hball, hface⟩ := exists_vanishCloseGapFastExtraction_of_forward (ho := ho)
    one_pos hBc hEllc hp hpA hk hk₀ hδ hθ hpm hmm hp₀ hm₀ hpe hme hloc
  obtain ⟨F', -, -⟩ := F.exists_change_metric hdir hc one_pos hB hExt hEll hBc hEllc hp hpA
    (fun n ↦ (scale_continuous (k n) δ).measurable) (fun n a ↦ (scale_pos (hk n) δ a).le) hθ hpm hmm
    hpe hme
  have h (j : Fin 4) := lowPre_ae_map hB.continuous hBc.continuous (hdir j) (hface j)
  exact ⟨_, F', fun j ↦ (h j).1, fun j ↦ lowPre_ae_map_ball hB.continuous hBc.continuous (hball j),
    fun j ↦ (h j).2⟩

/-- (8.17) and Lemma 8.11, for the field `low` of `GraphJoinPlateauLowCopyFaceData`, in a metric
with eight derivatives. The slow pairings of the position field are given in a smooth comparison
metric; the position measure of the low system is the image of their limit. For exponents above a
numerical bound the fast-angle limits exist when the finite-scale pairings of the readouts of
`orthogonal`, `gram` and `evolution` are small. -/
theorem exists_nonempty_vanishCloseLowFast_of_forward_metric :
    ∃ p₀ : ℕ, ∀ {p : ℕ} {P g : ℝ → ℝ}, p₀ ≤ p → Odd p →
      (hP : ∀ θ, HasDerivAt P (g θ) θ) → (hg : ∀ θ, HasDerivAt g (-(P θ ^ p)) θ) →
      0 < P 0 → Function.Even P → Function.Antiperiodic P Real.pi →
      let hPc : Continuous P := continuous_iff_continuousAt.mpr fun θ ↦ (hP θ).continuousAt
      let hgc : Continuous g := continuous_iff_continuousAt.mpr fun θ ↦ (hg θ).continuousAt
      ∀ {outer : ℝ} {ho : 0 < outer} {B Bc : Metric₃} {B₀ : Space →L[ℝ] Space}
        {phase : ℕ → ℝ → WeylPhaseAmbient} {k : ℕ → ℝ} {θ : ℕ → ℝ → Circle}
        {X Yp Ym : ℕ → ST → ℂ} {position : Measure (Carrier outer)}
        (L : GraphJoinPlateauLimitSymbols outer) (δ c N : ℝ) {R κ κ' : ℝ},
        classTwoThreshold ≤ 2 * Real.pi * N → IsFiniteMeasure position →
        0 < κ → ContDiff ℝ 8 B → (∀ p y, R ≤ ‖y‖ → B (p, y) = B₀) →
        (∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (B (p, y) x)) →
        0 < κ' → ContDiff ℝ ∞ Bc →
        (∀ p ∈ weylPhaseTorus, ∀ y x, κ' * ‖x‖ ^ 2 ≤ inner ℝ x (Bc (p, y) x)) →
        (∀ n, Measurable (phase n)) → (∀ n a, phase n a ∈ weylPhaseTorus) →
        (∀ n, 0 < k n) → Tendsto k atTop (𝓝 0) → 0 ≤ δ → (∀ n, Measurable (θ n)) →
        (∀ n, Measurable (X n)) → (∀ n, Measurable (Yp n)) → (∀ n, Measurable (Ym n)) →
        (∀ n t, t < 0 → ∀ ξ, X n (t, ξ) = 0) → (∀ n t, t < 0 → ∀ ξ, Yp n (t, ξ) = 0) →
        (∀ n t, t < 0 → ∀ ξ, Ym n (t, ξ) = 0) → free_of_bounded_frequencies MST X →
        free_of_bounded_frequencies MST Yp → free_of_bounded_frequencies MST Ym →
        (∀ κ : 𝓢(Space, ℂ), (∀ x ∈ ball (0 : Space) outer, κ x = 1) →
          Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral volume
            (fun w : ℝ × Space × Space ↦ 𝓕 (κ : Space → ℂ) w.2.1) (Yp n) - Yp n) 2 MST)
              atTop (𝓝 0) ∧
          Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral volume
            (fun w : ℝ × Space × Space ↦ 𝓕 (κ : Space → ℂ) w.2.1) (Ym n) - Ym n) 2 MST)
              atTop (𝓝 0)) →
        let H := fun n ↦ carrierScale (k n) δ
        (∀ q : WeylTestAmbient → ℝ, ContDiff ℝ ∞ q →
          Tendsto (vanishCloseLowSlowPairing ho Bc phase H X q) atTop
            (𝓝 (∫ x : Carrier outer, q x ∂position))) →
        (∀ (s : Bool) (n : ℤ), n ≠ 0 → ∀ (z : ℂ) (f : Ray → ℝ), ContDiff ℝ ∞ f →
          HasCompactSupport f → tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold} →
          VanishCloseLowPrelimit ho B phase H θ X Yp Ym
            (vanishCloseLowHarmonicReadout (Pi.single (if s then 0 else 1) z) n f) 0) →
        (∀ (n : ℤ) (z : ℂ) (f : Ray → ℝ), ContDiff ℝ ∞ f →
          HasCompactSupport f → tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold} →
          VanishCloseLowPrelimit ho B phase H θ X Yp Ym
            (vanishCloseLowHarmonicReadout (z • vanishCloseLowCross) n f) 0) →
        (∀ f : Ray → ℝ, ContDiff ℝ ∞ f →
          HasCompactSupport f → tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold} →
          VanishCloseLowPrelimit ho B phase H θ X Yp Ym (vanishCloseLowGramReadout p hPc hgc f) f) →
        (∀ (s : Bool) (f : Ray → ℝ), ContDiff ℝ ∞ f →
          HasCompactSupport f → tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold} →
          VanishCloseLowPrelimit ho B phase H θ X Yp Ym
            (vanishCloseLowEvolutionReadout L p hPc hgc δ c s f) 0) →
        ∃ (μ : Fin 4 → Measure (Carrier outer))
          (F : VanishCloseGapFastExtraction ho B phase H θ Yp Ym μ)
          (D : VanishCloseLowFast L p hPc hgc δ c N
            (vanishCloseFiniteMeasure outer (position.map (lowPreCarrierMap B Bc)) fun _ ↦ 1)),
          ∀ j, D.η j = vanishCloseLowLimitMeasure N (F.ν j) := by
  obtain ⟨p₀, h⟩ := exists_nonempty_vanishCloseLowFast_of_prelimit
  refine ⟨p₀, ?_⟩
  intro p P g hp hodd hP hg h₀ heven hanti hPc hgc outer ho B Bc B₀ phase k θ X Yp Ym position L δ c
    N R κ κ' hN hfin hκ hB hExt hEll hκ' hBc hEllc hpm hpA hk hk₀ hδ hθ hX hYp hYm hX₀ hYp₀ hYm₀ hXe
    hpe hme hloc H hpos hdiag hcross hgram hevol
  obtain ⟨μ, F, hdir, hball, hface⟩ := exists_vanishCloseGapFastExtraction_of_forward_metric
    (ho := ho) hκ hB hExt hEll hpm hpA hk hk₀ hδ hθ hYp hYm hYp₀ hYm₀ hpe hme hloc
  obtain ⟨hdir₀, hface₀⟩ := ae_unit_direction_and_faces_of_forward hk hk₀ hδ hX₀ hpos
  obtain ⟨hdir₁, hface₁⟩ := lowPre_ae_map hB.continuous hBc.continuous hdir₀ hface₀
  have hfin₁ : IsFiniteMeasure (position.map (lowPreCarrierMap B Bc)) :=
    Measure.isFiniteMeasure_map _ _
  have hpos₁ (q : WeylTestAmbient → ℝ) (hq : ContDiff ℝ ∞ q) :
      Tendsto (vanishCloseLowSlowPairing ho B phase H X q) atTop
        (𝓝 (∫ x : Carrier outer, q x ∂position.map (lowPreCarrierMap B Bc))) :=
    tendsto_vanishCloseLowPre_slow_change_metric (ho := ho) hdir₀ hκ hκ' hB hExt hEll hBc hEllc hpm
      hpA (fun n ↦ (scale_continuous (k n) δ).measurable) (fun n a ↦ (scale_pos (hk n) δ a).le) hX
      hXe hpos hq
  obtain ⟨D, hD⟩ := h hp hodd hP hg h₀ heven hanti L δ c N hN hfin₁ F hdir hball hface hdir₁ hface₁
    (fun q hq ↦ (hpos₁ q hq).comp F.strictMono.tendsto_atTop) hdiag hcross hgram hevol
  exact ⟨μ, F, D, hD⟩

end NLW

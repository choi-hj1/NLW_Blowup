module

public import NLW.Acoustic.VanishCloseLowLimitFast
public import NLW.Acoustic.VanishCloseLowLimitJoined
public import NLW.Acoustic.VanishCloseSymbolsSupport
public import NLW.Acoustic.GraphJoinSignedChartTransport

import all NLW.Acoustic.GraphJoinSignedChartTransport
import all NLW.Acoustic.VanishCloseOrderedFace
import NLW.Acoustic.VanishCloseSignedSlices
import NLW.Acoustic.VanishCloseReadoutWindow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The low fields of the face data from forward low fields

Lemmas 8.7 and 8.11, and (8.13) for finite `k`. The low fields vanish at negative times, escape
bounded frequencies and are reproduced by the spatial plateaus of the ball of the tests. This gives
an extraction with the fast angle and the support of its measures. So only the finite-scale pairings
remain for the fast-angle limits, and only the positive-frequency identity and the equality of the
currents on the overlap remain for the joined identity.

* `exists_vanishCloseGapFastExtraction_of_forward`: extraction with the fast angle, with support.
* `exists_nonempty_vanishCloseLowFast_of_forward`: the fast-angle limits of the low system.
* `exists_vanishCloseLowFast_joined_law_carrier`: the joined identity for measures on the carrier.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexOrder ContDiff FourierTransform InnerProductSpace NNReal SchwartzMap Topology

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)
local notation "ST" => ℝ × Space
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

section Extraction

variable {outer : ℝ} {ho : 0 < outer} {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {phase : ℕ → ℝ → WeylPhaseAmbient} {k : ℕ → ℝ} {δ : ℝ}

/-- A slow limit of a field which vanishes at negative times is carried by unit directions and by
the two faces. Freezing the scale at negative times does not change the pairings. -/
theorem ae_unit_direction_and_faces_of_forward (hk : ∀ n, 0 < k n) (hk₀ : Tendsto k atTop (𝓝 0))
    (hδ : 0 ≤ δ) {X : ℕ → ST → ℂ} (hX₀ : ∀ n t, t < 0 → ∀ ξ, X n (t, ξ) = 0)
    {μ : Measure (Carrier outer)} [IsFiniteMeasure μ]
    (hpos : ∀ q : WeylTestAmbient → ℝ, ContDiff ℝ ∞ q →
      Tendsto (vanishCloseLowSlowPairing ho B phase (fun n ↦ carrierScale (k n) δ) X q) atTop
        (𝓝 (∫ x : Carrier outer, q x ∂μ))) :
    (∀ᵐ x ∂μ, ‖x.val.2.2.1‖ = 1) ∧ ∀ᵐ x ∂μ, x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1 := by
  let H n t := carrierScale (k n) δ t
  let N n t := max 1 (Real.log (1 / H n t))
  let H' n t := H n (max t 0)
  let N' n t := N n (max t 0)
  have ht : Tendsto k atTop (𝓝[>] (0 : ℝ)) := tendsto_nhdsWithin_iff.mpr ⟨hk₀, .of_forall hk⟩
  have hlog : Tendsto (fun n ↦ Real.log (1 / k n)) atTop atTop := by
    have hj := Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp ht)
    change Tendsto (fun n ↦ Real.log ((k n)⁻¹)) atTop atTop at hj
    simpa only [one_div] using hj
  have hformula (n : ℕ) (t : ℝ) : Real.log (1 / H n t) = Real.log (1 / k n) + δ * t := by
    simp only [H, carrierScale, one_div, Real.log_inv,
      Real.log_mul (hk n).ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hNtop (R : ℝ) : ∀ᶠ n in atTop, ∀ t, R ≤ N' n t := by
    filter_upwards [hlog.eventually_ge_atTop R] with n hn t
    change R ≤ max 1 (Real.log (1 / H n (max t 0)))
    rw [hformula]
    exact hn.trans ((le_add_of_nonneg_right (mul_nonneg hδ (le_max_right _ _))).trans
      (le_max_right _ _))
  refine ⟨ae_norm_direction_eq_one_of_evaluatedWeyl_limit μ vanishClose_one_sub_sourceCutoff_zero
    (fun {q} hq ↦ hpos q hq), ?_⟩
  refine ae_two_scale_faces_of_evaluatedWeylPairing_limits (τ := (volume : Measure ℝ)) (B := B)
    (χ := graphSourceCutoff ho (lt_add_one outer))
    (ρ := fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) μ (p := phase) (H := H')
    (N := N') (u := X) (fun n t ↦ (scale_pos (hk n) δ (max t 0)).le) hNtop (fun {q} hq ↦ ?_)
  refine (hpos q hq).congr fun n ↦ ?_
  apply graph_join_evaluated_pairing_eq_of_forward_support
  · intro t ht
    simp only [H', N', H, N, max_eq_left ht, and_self]
  · exact fun t ht ξ ↦ hX₀ n t ht ξ

/-- By positivity of the matrix measure a set which is null for the two fields is null for all
polarizations. -/
private theorem lowLimit_polarization_null {Z : Type*} [MeasurableSpace Z] {ν : Fin 4 → Measure Z}
    (hfin : ∀ j, IsFiniteMeasure (ν j))
    (hpsd : ∀ s, MeasurableSet s → (weylMatrixMeasure ν s).PosSemidef) {s : Set Z}
    (hs : MeasurableSet s) (h₀ : ν 0 s = 0) (h₁ : ν 1 s = 0) (j : Fin 4) : ν j s = 0 := by
  have hr₀ : (ν 0).real s = 0 := by rw [measureReal_def, h₀, ENNReal.toReal_zero]
  have hr₁ : (ν 1).real s = 0 := by rw [measureReal_def, h₁, ENNReal.toReal_zero]
  have hq (a : ℂ) := (Complex.nonneg_iff.mp
    ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hpsd s hs)).2 (![1, a] : Fin 2 → ℂ))).1
  have hle (i : Fin 4) (h : (ν i).real s ≤ 0) : ν i s = 0 := by
    have := hfin i
    exact (measureReal_eq_zero_iff).mp (le_antisymm h measureReal_nonneg)
  have h2 := hq (-1)
  have h3 := hq (-Complex.I)
  simp [weylMatrixMeasure, weylPolarizationMatrix, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, hr₀, hr₁] at h2 h3
  fin_cases j
  · exact h₀
  · exact h₁
  · exact hle 2 (by linarith only [h2])
  · exact hle 3 (by linarith only [h3])

variable {θ : ℕ → ℝ → Circle} {Yp Ym : ℕ → ST → ℂ}

/-- Lemma 8.11: two forward fields which escape bounded frequencies and are localized in the ball of
the tests have an extraction with the fast angle. Its slow marginals are carried by unit directions,
the closed ball and the two faces. -/
theorem exists_vanishCloseGapFastExtraction_of_forward {c : ℝ} (hc : 0 < c) (hB : ContDiff ℝ ∞ B)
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
  let χ := graphSourceCutoff ho (lt_add_one outer)
  let ρ := fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x
  let H n := carrierScale (k n) δ
  let N n a := max 1 (Real.log (1 / H n a))
  obtain ⟨hχs, hχc, hχK, hχb, hχ₁⟩ := graph_source_cutoff_spec ho (lt_add_one outer)
  obtain ⟨hρs, _, hρK, hρb, hρ₁⟩ :=
    graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two
  obtain ⟨hρc, hhi⟩ := vanishClose_frequencyCutoff_spec
  let χ₁ (x : Space) : ℂ := χ x
  have hχ₁c : HasCompactSupport χ₁ := hχc.mono (fun x hx hz ↦ hx (by
    change (graphSourceCutoff ho (lt_add_one outer) x : ℂ) = 0
    rw [hz, Complex.ofReal_zero]))
  let κ := hχ₁c.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hχs)
  have hκ (x : Space) : κ x = (χ x : ℂ) := rfl
  have hχ₁' (x : Space) (hx : x ∈ ball (0 : Space) outer) : χ x = 1 :=
    hχ₁ x (ball_subset_closedBall hx)
  have hκ₁ (x : Space) (hx : x ∈ ball (0 : Space) outer) : κ x = 1 := by
    rw [hκ, hχ₁' x hx, Complex.ofReal_one]
  have hρb' (x : Space) : |ρ x| ≤ 1 := by
    have hx := hρb x
    change |1 - graphSourceCutoff zero_lt_one one_lt_two x| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]
    exact sub_le_self 1 hx.1
  have hlo (x : Space) (hx : ‖x‖ < 1) : ρ x = 0 := by
    change 1 - graphSourceCutoff zero_lt_one one_lt_two x = 0
    rw [hρ₁ x (mem_closedBall_zero_iff.mpr hx.le), sub_self]
  have hHm (n : ℕ) : Measurable (H n) := (scale_continuous (k n) δ).measurable
  have hNm (n : ℕ) : Measurable (N n) :=
    measurable_const.max ((measurable_const.div (hHm n)).log)
  have hloc' (j : Fin 2) :
      let f := (![Yp, Ym] : Fin 2 → ℕ → ST → ℂ) j
      Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral volume
        (fun z : ℝ × Space × Space ↦ 𝓕 (κ : Space → ℂ) z.2.1) (f n) - f n) 2 MST)
        atTop (𝓝 0) := by
    fin_cases j
    · exact (hloc κ hκ₁).1
    · exact (hloc κ hκ₁).2
  obtain ⟨R, _, hR, _⟩ := exists_weylPolynomialBox (outer + 1)
  obtain ⟨τ, ν, μ, E, hτ, _, hfin, _, hpsd, _, _, hmap, hslow, hjoint⟩ :=
    exists_subseq_fastWeyl_matrix_measure (τ := (volume : Measure ℝ)) (r := outer + 1) (R := R)
      hR hc hEll hB hχs (fun x ↦ (hχb x).1) (fun x hx ↦ ball_subset_closedBall (hχK hx))
      (contDiff_const.sub hρs) hρb' zero_lt_one zero_le_two hlo hhi hp hpA hHm
      (fun n a ↦ (scale_pos (hk n) δ a).le) hNm
      (fun n a ↦ zero_lt_one.trans_le (le_max_left 1 (Real.log (1 / H n a))))
      κ hκ hθ hpm hmm hpe hme hloc'
  have hμf (j : Fin 4) : IsFiniteMeasure (μ j) := by
    have := hfin j
    rw [← hmap j]
    exact Measure.isFiniteMeasure_map _ _
  -- directions and faces
  have hU₀ (j : Fin 4) (n : ℕ) (t : ℝ) (ht : t < 0) (ξ : Space) :
      weylLpPolarization (Yp (τ n)) (Ym (τ n)) j (t, ξ) = 0 := by
    fin_cases j <;> simp [weylLpPolarization, Pi.add_apply, Pi.smul_apply, hp₀ _ _ ht, hm₀ _ _ ht]
  have hface (j : Fin 4) := ae_unit_direction_and_faces_of_forward (ho := ho) (B := B)
    (phase := phase ∘ τ) (k := k ∘ τ) (μ := μ j) (fun n ↦ hk (τ n)) (hk₀.comp hτ.tendsto_atTop) hδ
    (hU₀ j) (fun q hq ↦ hslow j hq)
  -- the ball, first for the two fields and then for all polarizations
  have hball₀ : ∀ᵐ x ∂μ 0, ‖x.val.2.1‖ ≤ outer :=
    ae_norm_le_of_evaluatedWeyl_limit ho (μ 0) hχs hχc hχ₁' hρc zero_le_two hhi
      (free_of_bounded_frequencies_comp hpe hτ.tendsto_atTop) (fun n ↦ hpm (τ n))
      (fun κ hκ ↦ (hloc κ hκ).1.comp hτ.tendsto_atTop) (fun {_} hq ↦ hslow 0 hq)
  have hball₁ : ∀ᵐ x ∂μ 1, ‖x.val.2.1‖ ≤ outer :=
    ae_norm_le_of_evaluatedWeyl_limit ho (μ 1) hχs hχc hχ₁' hρc zero_le_two hhi
      (free_of_bounded_frequencies_comp hme hτ.tendsto_atTop) (fun n ↦ hmm (τ n))
      (fun κ hκ ↦ (hloc κ hκ).2.comp hτ.tendsto_atTop) (fun {_} hq ↦ hslow 1 hq)
  have hball (j : Fin 4) : ∀ᵐ x ∂μ j, ‖x.val.2.1‖ ≤ outer := by
    have hm : MeasurableSet {x : Carrier outer | ‖x.val.2.1‖ ≤ outer}ᶜ :=
      (measurableSet_le (continuous_snd.fst.comp continuous_subtypeVal).norm.measurable
        measurable_const).compl
    have h (i : Fin 4) := hmap i ▸ Measure.map_apply (μ := ν i) measurable_snd hm
    have hz := lowLimit_polarization_null hfin hpsd (measurable_snd hm)
      ((h 0).symm.trans hball₀) ((h 1).symm.trans hball₁) j
    exact (h j).trans hz
  exact ⟨μ, ⟨τ, ν, hτ, hfin, hpsd, hmap, fun j q hq hqs hqj ↦
    hjoint j hq hqs fun k hk ↦ (hqj k hk).continuousOn⟩, fun j ↦ (hface j).1, hball,
      fun j ↦ (hface j).2⟩

end Extraction

/-- (8.17) and Lemma 8.11, for the field `low` of `GraphJoinPlateauLowCopyFaceData`. The two low
fields are forward, escape bounded frequencies and are localized in the ball of the tests; the slow
pairings of the position field converge to the position measure. For exponents above a numerical
bound the fast-angle limits exist when the finite-scale pairings of the readouts of `orthogonal`,
`gram` and `evolution` are small. The extraction and all support properties are proved. -/
theorem exists_nonempty_vanishCloseLowFast_of_forward :
    ∃ p₀ : ℕ, ∀ {p : ℕ} {P g : ℝ → ℝ}, p₀ ≤ p → Odd p →
      (hP : ∀ θ, HasDerivAt P (g θ) θ) → (hg : ∀ θ, HasDerivAt g (-(P θ ^ p)) θ) →
      0 < P 0 → Function.Even P → Function.Antiperiodic P Real.pi →
      let hPc : Continuous P := continuous_iff_continuousAt.mpr fun θ ↦ (hP θ).continuousAt
      let hgc : Continuous g := continuous_iff_continuousAt.mpr fun θ ↦ (hg θ).continuousAt
      ∀ {outer : ℝ} {ho : 0 < outer} {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
        {phase : ℕ → ℝ → WeylPhaseAmbient} {k : ℕ → ℝ} {θ : ℕ → ℝ → Circle}
        {X Yp Ym : ℕ → ST → ℂ} {position : Measure (Carrier outer)}
        (L : GraphJoinPlateauLimitSymbols outer) (δ c N : ℝ) {κ : ℝ},
        classTwoThreshold ≤ 2 * Real.pi * N → IsFiniteMeasure position →
        0 < κ → ContDiff ℝ ∞ B →
        (∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (B (p, y) x)) →
        (∀ n, Measurable (phase n)) → (∀ n a, phase n a ∈ weylPhaseTorus) →
        (∀ n, 0 < k n) → Tendsto k atTop (𝓝 0) → 0 ≤ δ → (∀ n, Measurable (θ n)) →
        (∀ n, Measurable (Yp n)) → (∀ n, Measurable (Ym n)) →
        (∀ n t, t < 0 → ∀ ξ, X n (t, ξ) = 0) → (∀ n t, t < 0 → ∀ ξ, Yp n (t, ξ) = 0) →
        (∀ n t, t < 0 → ∀ ξ, Ym n (t, ξ) = 0) →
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
          Tendsto (vanishCloseLowSlowPairing ho B phase H X q) atTop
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
            (vanishCloseFiniteMeasure outer position fun _ ↦ 1)),
          ∀ j, D.η j = vanishCloseLowLimitMeasure N (F.ν j) := by
  obtain ⟨p₀, h⟩ := exists_nonempty_vanishCloseLowFast_of_prelimit
  refine ⟨p₀, ?_⟩
  intro p P g hp hodd hP hg h₀ heven hanti hPc hgc outer ho B phase k θ X Yp Ym position L δ c N κ
    hN hfin hκ hB hEll hpm hpA hk hk₀ hδ hθ hYp hYm hX₀ hYp₀ hYm₀ hpe hme hloc H hpos hdiag hcross
    hgram hevol
  obtain ⟨μ, F, hdir, hball, hface⟩ := exists_vanishCloseGapFastExtraction_of_forward (ho := ho) hκ
    hB hEll hpm hpA hk hk₀ hδ hθ hYp hYm hYp₀ hYm₀ hpe hme hloc
  obtain ⟨hdir₀, hface₀⟩ := ae_unit_direction_and_faces_of_forward hk hk₀ hδ hX₀ hpos
  obtain ⟨D, hD⟩ := h hp hodd hP hg h₀ heven hanti L δ c N hN hfin F hdir hball hface hdir₀ hface₀
    (fun q hq ↦ (hpos q hq).comp F.strictMono.tendsto_atTop) hdiag hcross hgram hevol
  exact ⟨μ, F, D, hD⟩

section Joined

/-- The ray states of a measure on the carrier with unit directions over the closed ball lie in the
box below every magnitude. -/
private theorem lowLimit_ae_box {outer : ℝ} {μ : Measure (Carrier outer)}
    (hdir : ∀ᵐ x ∂μ, ‖x.val.2.2.1‖ = 1) (hball : ∀ᵐ x ∂μ, ‖x.val.2.1‖ ≤ outer) (d : ℝ) :
    ∀ᵐ x ∂vanishCloseFiniteMeasure outer μ (fun _ ↦ 1),
      x 10 ≤ d → x ∈ vanishCloseRayBox outer 0 d := by
  filter_upwards [GraphJoinFailureSequence.vanishClose_ae_window_mem_ball_box_slot
    measurable_graphJoinCompactMagnitude hdir hball 0 d,
    GraphJoinPlateauOrderedFaceData.ae_magnitude_nonneg μ] with x hx hx₀ hxd
  exact hx ⟨hx₀, hxd⟩

/-- (8.13) for all finite `k`: the field `joined_law` of `GraphJoinPlateauLowCopyFaceData` for its
position measure and its currents. These are absolutely continuous with respect to a measure `m₀`
carried by unit directions over the closed ball. The remaining inputs are the positive-frequency
identity above some `b < k_- / (2 π)` and the equality of the two currents between `b` and the
threshold. -/
theorem exists_vanishCloseLowFast_joined_law_carrier :
    ∃ p₀ : ℕ, ∀ {p : ℕ} {P g : ℝ → ℝ}, p₀ ≤ p → Odd p →
      (hP : ∀ θ, HasDerivAt P (g θ) θ) → (hg : ∀ θ, HasDerivAt g (-(P θ ^ p)) θ) →
      0 < P 0 → Function.Even P → Function.Antiperiodic P Real.pi →
      let hPc : Continuous P := continuous_iff_continuousAt.mpr fun θ ↦ (hP θ).continuousAt
      let hgc : Continuous g := continuous_iff_continuousAt.mpr fun θ ↦ (hg θ).continuousAt
      ∀ {outer : ℝ} {L : GraphJoinPlateauLimitSymbols (outer + 1)} {δ c N b : ℝ}
        {m₀ position : Measure (Carrier outer)} {current : Bool → Measure (Carrier outer)},
        IsFiniteMeasure position → (∀ s, IsFiniteMeasure (current s)) →
        (∀ᵐ x ∂m₀, ‖x.val.2.2.1‖ = 1) → (∀ᵐ x ∂m₀, ‖x.val.2.1‖ ≤ outer) →
        position ≪ m₀ → (∀ s, current s ≪ m₀) →
        let ν := vanishCloseFiniteMeasure outer position fun _ ↦ 1
        let J := fun s ↦ vanishCloseFiniteMeasure outer (current s) fun _ ↦ 1
        ∀ F : VanishCloseLowFast (L.mono (le_add_of_nonneg_right zero_le_one) :
          GraphJoinPlateauLimitSymbols outer) p hPc hgc δ c N ν,
        2 * Real.pi * b < classTwoThreshold →
        (∀ f : Ray → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          tsupport f ⊆ {x | b < x 10 ∧ 2 * Real.pi * x 10 < classTwoThreshold} →
          (∫ x, f x ∂J true) - ∫ x, f x ∂J false =
            (∫ x, f x ∂vanishCloseLowCopies F.η true) -
              ∫ x, f x ∂vanishCloseLowCopies F.η false) →
        vanishCloseWindowSignedLawAbove b (L.field δ c) ν (J true) (J false) →
        ∀ f : Ray → ℝ, ContDiff ℝ ∞ f → (∃ d, ∀ x, d < x 10 → f x = 0) →
          (∫ x, vanishCloseTransport (L.field δ c) f x 0 ∂ν) +
            ((∫ x, (vanishCloseTransport (L.field δ c) f x 1 -
                vanishCloseTransport (L.field δ c) f x 0)
                ∂lowSignJoinCurrent (fun x : Ray ↦ 2 * Real.pi * x 10)
                  (vanishCloseLowCopies F.η) J true) -
              (∫ x, (vanishCloseTransport (L.field δ c) f x 1 -
                vanishCloseTransport (L.field δ c) f x 0)
                ∂lowSignJoinCurrent (fun x : Ray ↦ 2 * Real.pi * x 10)
                  (vanishCloseLowCopies F.η) J false)) = 0 := by
  obtain ⟨p₀, h⟩ := exists_vanishCloseLowFast_joined_law
  refine ⟨p₀, ?_⟩
  intro p P g hp hodd hP hg h₀ heven hanti hPc hgc outer L δ c N b m₀ position current hfin hfinc
    hdir hball hac hacc ν J F hb hover hlaw
  have hF (μ : Measure (Carrier outer)) [IsFiniteMeasure μ] :
      IsFiniteMeasure (vanishCloseFiniteMeasure outer μ fun _ ↦ 1) :=
    isFiniteMeasure_logFaceRescaledMeasure _ _ (fun _ ↦ le_rfl)
  exact h hp hodd hP hg h₀ heven hanti (hF position) (fun s ↦ hF (current s)) F
    (lowLimit_ae_box (hdir.filter_mono hac.ae_le) (hball.filter_mono hac.ae_le))
    (fun s ↦ lowLimit_ae_box (hdir.filter_mono (hacc s).ae_le) (hball.filter_mono (hacc s).ae_le))
    hb hover hlaw

end Joined

end NLW

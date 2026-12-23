module

public import NLW.Acoustic.GraphBasicRampLimit
public import NLW.Acoustic.GraphBasicBracketLimits
public import NLW.Acoustic.GraphJoinUniformEndpoint
import all NLW.Acoustic.GraphJoinUniformEndpoint
public import NLW.Acoustic.GraphTrialUniformMetric
public import NLW.Acoustic.GraphTrialAllMetricJets
public import NLW.Acoustic.GraphTrialPotentialJets
public import NLW.Scalar.LevelGapRealizedMetricBudgets
import all NLW.Acoustic.GraphTrialGeometricPotential

/-! # The ramp error of the realized basic counterexample sequence

The sequences in step 1 of the proof of Theorem 5, with the ramp of the formal proof. The ramp-error
limit `tendsto_graph_basic_ramp_error_pairing_of_compact_tests` assumes, for the coefficients of the
realized graph, uniform metric jets, entry and time derivative bounds, a spatial Lipschitz bound on
the potential and exterior constancy of the metric. For the globally extended coefficients with any
plateau radius `rc ∈ (0, r)` (in particular the radius `r - (r - 1) / 8` of the endpoint tests and
the enlarged radius `1 + 15 * (r - 1) / 16`) all of these hold with constants fixed before the
scale:

* metric bounds and ellipticity from `exists_graph_join_uniform_ramp_constants`,
* first spatial jets from `exists_graph_trial_uniform_metric_bounds`,
* scaled time jets from `exists_graph_trial_all_metric_jets`,
* exterior constancy from `graph_global_coefficients_eq_exterior`,
* the potential gradient from the geometric spatial growth
  (`exists_graph_global_potential_spatial_growth`).

Combined with the bracket normalization and the truncated time bound of
`exists_graph_join_realized_basic_carrier_obstruction`, the ramp error of the
actual basic counterexample sequence tends to zero.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space
local notation "N₂" => scalarL2Norm

private theorem norm_levelRampSpatialDirection_realized_ramp (i : Fin 3) :
    ‖levelRampSpatialDirection i‖ = 1 := by
  have he := norm_graph_join_ramp_spatial_direction i
  rwa [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)] at he

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

/-- Corollary 6.7(iv), for the ramp of the formal proof: the metric hypotheses of the ramp-error
limit hold for the globally extended metric of the realized trial at every plateau radius `rc ∈ (0,
r)`, with constants fixed before the scale `h`. -/
theorem exists_graph_join_realized_ramp_metric_bounds
    {p : ℕ} (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave)
    (base : Slow → ℝ) {L₁ L₂ δ a₀ r R ε w M t₀ h₀ b μ η rc : ℝ}
    {P g : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P g corr wave
      t₀ h₀ b μ)
    (hδ : 0 < δ) (hη : 0 < η) (hrc : 0 < rc) (hrcr : rc < r) (hw : 0 < w) (hε : 0 < ε) :
    let L := graphTrialBallGraphChart eG
    let Bext := trialBallCoefficientExtension eG 2060 R base
    let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
    let ψ (h : ℝ) (q : ST) := graphTrialIndependentSmoothedGraph L Bext Fext
      ((q.1 • rate, acousticScale h δ q.1), q)
    let d := fun h ↦ graphGlobalMatrix t₀ η hrc hrcr (ψ h)
    ∃ (S : Set Space) (xExt : Space) (c Mm D Djet : ℝ),
      IsCompact S ∧ 0 < c ∧ 1 ≤ Mm ∧ 1 ≤ Mm * Real.sqrt c ∧ δ ≤ D ∧ 1 ≤ Djet ∧
      ∀ h ∈ Ioo (0 : ℝ) h₀,
        (∀ j k, ContDiff ℝ ∞ (d h j k)) ∧
        (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ j, ∑ k, d h j k z * ξ j * ξ k) ∧
        (∀ t x, x ∉ S → ∀ j k, d h j k (t, x) = d h j k (t, xExt)) ∧
        (∀ a j k x, |d h j k (a, x)| ≤ D) ∧
        (∀ a j k x, |deriv (fun t ↦ d h j k (t, x)) a| ≤ D) ∧
        ∀ a, t₀ + 2 * η < a →
          let B := levelScheduleMetric (d h)
          let bj := fun x (j : Fin 3) ↦ iteratedDeriv (j : ℕ) (fun t ↦ B t x) a
          (∀ x, ContDiff ℝ 2 (fun t ↦ B t x)) ∧
          (∀ x ξ, levelMetricSq (B a x) ξ ≤ Mm ^ 2 * ‖ξ‖ ^ 2) ∧ ContDiff ℝ ∞ bj ∧
          (∀ k ≤ 2 * 9, ∀ x, ‖iteratedFDeriv ℝ k bj x‖ ≤
            Djet ^ k * Djet / Real.sqrt (sourceScheduleScale h δ a) ^ k) ∧
          (∀ j x, ‖fderiv ℝ (B a) x (levelRampSpatialDirection j)‖ ≤ Djet) := by
  intro L Bext Fext ψ d
  rcases hData with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hG103, hG103bd, _, _, _, _, _, _, _, ht₀, _, _, _, _, _, _, _, _, _, _, _, hrealize⟩
  have hreal (h : ℝ) (hh : h ∈ Ioo (0 : ℝ) h₀) : ∃ graph : RegularGraphTrial h δ t₀,
      graph.r = r ∧ w / 2 ≤ graph.wMin ∧ ε / 2 ≤ graph.ε ∧ graph.ψ = ψ h := by
    obtain ⟨_, _, graph, hrad, hgap, hmin, _, _, _, _, hψ, _⟩ := hrealize h hh
    exact ⟨graph, hrad, hmin.ge, hgap.ge, hψ⟩
  obtain ⟨c, D, Mm, _, hc, hMm, hcM, hδD, _, hramp⟩ :=
    exists_graph_join_uniform_ramp_constants rate L hη hrc hrcr (half_pos hw) (half_pos hε)
      0 (fun h hh ↦ (hrealize h hh).2.1) hG103 hG103bd hreal
  obtain ⟨_, _, D₀, _, hbound⟩ := exists_graph_trial_uniform_metric_bounds rate L hη hrc hrcr
    (half_pos hw) (half_pos hε) (fun h hh ↦ (hrealize h hh).2.1) hG103 hG103bd
  obtain ⟨Dj, hDj, hjets⟩ := exists_graph_trial_all_metric_jets rate L hδ.le hη hrc hrcr
    (half_pos hw) (half_pos hε) (fun h hh ↦ (hrealize h hh).2.1)
    (fun i hi ↦ (hG103 i hi).of_le (by decide))
    (fun i hi j hj ↦ hG103bd i hi j (hj.trans (by decide)))
  let κ := ∑ i, ∑ j, ‖levelMetricUnit i j‖
  let Djet := max (Dj 0) (κ * D₀)
  have hD0 : 0 ≤ Dj 0 := zero_le_one.trans (hDj 0)
  have hle : Dj 0 ≤ Djet := le_max_left _ _
  let χ := graphSourceCutoff hrc hrcr
  have hspec := graph_source_cutoff_spec hrc hrcr
  obtain ⟨xExt, hxr⟩ := exists_norm_eq Space (hrc.trans hrcr).le
  have hxExt : xExt ∉ tsupport χ := by
    intro hx
    have hb := hspec.2.2.1 hx
    rw [mem_ball_zero_iff, hxr] at hb
    exact lt_irrefl _ hb
  refine ⟨tsupport χ, xExt, c, Mm, D, Djet, hspec.2.1.isCompact, hc, hMm, hcM,
    (le_abs_self δ).trans hδD, (hDj 0).trans hle, fun h hh ↦ ?_⟩
  obtain ⟨hell, hup, hgb, hgt, _⟩ := hramp h hh
  obtain ⟨graph, hrad, hmin, hgap, hψ⟩ := hreal h hh
  obtain ⟨-, hg, -, -, -, hjoint, -, -⟩ := hbound h hh graph hrad hmin hgap hψ
  obtain ⟨hsl, hjet⟩ := hjets h hh graph hrad hmin hgap hψ
  rw [hψ] at hg hjoint hsl hjet
  refine ⟨hg, hell, fun t x hx j k ↦ ?_, hgb, hgt, fun a ha ↦ ?_⟩
  · have hA := graph_global_coefficients_eq_exterior (t₀ := t₀) (η := η) hrc hrcr 0 (ψ h)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (z := (t, x)) hx
    have hB := graph_global_coefficients_eq_exterior (t₀ := t₀) (η := η) hrc hrcr 0 (ψ h)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (z := (t, xExt)) hxExt
    exact (hA.2.1 j k).trans (hB.2.1 j k).symm
  have ha₀ : 0 ≤ a := by linarith only [ht₀, hη, ha]
  obtain ⟨hJs, hJb⟩ := hjet 0 a ha₀
  refine ⟨fun x ↦ (hsl x).of_le (by simp), fun x ξ ↦ ?_, hJs, fun k hk x ↦ ?_, fun j x ↦ ?_⟩
  · rw [levelScheduleMetric_sq]
    exact hup (a, x) ξ
  · refine (hJb k (by omega) x).trans (div_le_div_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ hD0 hle k) hle hD0 (pow_nonneg (hD0.trans hle) _))
      (by positivity))
  · have hB1 : ‖iteratedFDeriv ℝ 1 (levelScheduleMetric (d h) a) x‖ ≤ κ * D₀ :=
      norm_iteratedFDeriv_levelScheduleMetric_le hg a 1 x fun i k ↦
        (norm_iteratedFDeriv_graph_spatial_slice_le (hg i k) a x 1).trans
          ((hjoint 1 (by decide) (a, x)).2 i k)
    calc ‖fderiv ℝ (levelScheduleMetric (d h) a) x (levelRampSpatialDirection j)‖
        ≤ ‖fderiv ℝ (levelScheduleMetric (d h) a) x‖ * ‖levelRampSpatialDirection j‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 1 (levelScheduleMetric (d h) a) x‖ := by
          rw [norm_levelRampSpatialDirection_realized_ramp, mul_one, norm_iteratedFDeriv_one]
      _ ≤ κ * D₀ := hB1
      _ ≤ Djet := le_max_right _ _

/-- Corollary 6.7(iv), for the ramp of the formal proof: the physical potential of the realized
trial, with the global extension at any plateau radius `rc ∈ (0, r)`, is smooth and spatially
Lipschitz on the forward half line, uniformly in the scale `h`. -/
theorem exists_graph_join_realized_ramp_potential_lipschitz
    {p : ℕ} (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave)
    (base : Slow → ℝ) {L₁ L₂ δ a₀ r R ε w M t₀ h₀ b μ η rc : ℝ}
    {P g : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P g corr wave
      t₀ h₀ b μ)
    (hδ : 0 < δ) (hη : 0 < η) (hrc : 0 < rc) (hrcr : rc < r) (hw : 0 < w) (hε : 0 < ε) :
    let L := graphTrialBallGraphChart eG
    let Q := graphTrialBallWaveChart eW
    let Pwave := P ∘ graphTrialBallFastAngle eW
    let Bext := trialBallCoefficientExtension eG 2060 R base
    let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
    let Uext := fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)
    let ψ (h : ℝ) (q : ST) := graphTrialIndependentSmoothedGraph L Bext Fext
      ((q.1 • rate, acousticScale h δ q.1), q)
    let Φ := fun h ↦ graphTrialSmoothedProfile Q Pwave Uext ∘ graphTrialClock rate h δ
    let W := fun h ↦ graphGlobalPotential t₀ η hrc hrcr p (ψ h) (Φ h)
      (sourceScheduleScale h δ) (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)))
    let V := fun h ↦ graphJoinPhysicalPotential h δ (W h) (fun a ↦ (p : ℝ) * P a ^ (p - 1))
    ∃ Lp : ℝ, 0 ≤ Lp ∧ ∀ h ∈ Ioo (0 : ℝ) h₀, ContDiff ℝ ∞ (V h) ∧
      ∀ a, 0 ≤ a → ∀ x y : Space, |V h (a, x) - V h (a, y)| ≤ Lp * ‖x - y‖ := by
  intro L Q Pwave Bext Fext Uext ψ Φ W V
  have hPs : ContDiff ℝ ∞ P := hData.1
  obtain ⟨hscale, hsm, hgrowth⟩ := realized_potential_local_growth hData hw hε
  let I := Ioo (0 : ℝ) h₀
  obtain ⟨hWs, hWb⟩ := exists_graph_global_potential_spatial_growth (ι := I) (t₀ := t₀)
    (η := η) (h := fun i ↦ i.val) p 2
    (ψ := fun i ↦ graphJoinRealizedPotentialPhase rate eG R base corr i.val δ)
    (V := fun i ↦ graphJoinRealizedPotentialProfile rate eW R P wave i.val δ)
    (H := fun i ↦ sourceScheduleScale i.val δ) (P := fun i ↦ P ∘ acousticFastPhase i.val δ)
    hη hrc hrcr hδ.le (fun i ↦ i.property.1) (fun i a ha ↦ hscale i.val i.property a ha)
    (fun i ↦ hsm i.val i.property)
    (fun n ↦ by
      obtain ⟨C, hC, hc⟩ := hgrowth n
      exact ⟨C, hC, fun i a x ha hx ↦ hc i.val i.property a ha x hx⟩)
  obtain ⟨C₁, hC₁, hC1⟩ := hWb 1
  refine ⟨C₁, hC₁, fun h hh ↦ ?_⟩
  let i : I := ⟨h, hh⟩
  have hθ : P ∘ acousticFastPhase h δ = fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)) := by
    funext a
    simp only [Function.comp_apply, acousticFastPhase, ite_eq_right hδ.ne', sourceScheduleScale,
      neg_mul, Real.exp_neg, ← div_eq_mul_inv]
    rw [← mul_div_assoc, one_div_div]
  have heq : W h = graphGlobalPotential t₀ η hrc hrcr p
      (graphJoinRealizedPotentialPhase rate eG R base corr h δ)
      (graphJoinRealizedPotentialProfile rate eW R P wave h δ)
      (sourceScheduleScale h δ) (P ∘ acousticFastPhase h δ) := by
    rw [hθ]
    rfl
  have hW : ContDiff ℝ ∞ (W h) := by
    rw [heq]
    exact hWs i
  have hH : ContDiff ℝ ∞ (sourceScheduleScale h δ) :=
    contDiff_const.mul ((contDiff_const.mul contDiff_id).exp)
  have hHne (a : ℝ) : sourceScheduleScale h δ a ≠ 0 := (mul_pos hh.1 (Real.exp_pos _)).ne'
  have hclock : ContDiff ℝ ∞ (fun s ↦ 1 / (δ * sourceScheduleScale h δ s)) :=
    contDiff_const.div (contDiff_const.mul hH) (fun s ↦ mul_ne_zero hδ.ne' (hHne s))
  refine ⟨?_, fun a ha x y ↦ ?_⟩
  · change ContDiff ℝ ∞ (fun z : ST ↦ (sourceScheduleScale h δ z.1)⁻¹ ^ 2 *
      ((p : ℝ) * P (1 / (δ * sourceScheduleScale h δ z.1)) ^ (p - 1)) + W h z)
    exact (((hH.inv hHne).pow 2).comp contDiff_fst |>.mul
      ((contDiff_const.mul ((hPs.comp hclock).pow _)).comp contDiff_fst)).add hW
  have hdiff : V h (a, x) - V h (a, y) = W h (a, x) - W h (a, y) :=
    add_sub_add_left_eq_sub _ _ _
  rw [hdiff, ← Real.norm_eq_abs]
  let f := fun z : Space ↦ W h (a, z)
  have hf : ContDiff ℝ ∞ f := hW.comp (contDiff_const.prodMk contDiff_id)
  have hb (z : Space) : ‖fderiv ℝ f z‖ ≤ C₁ := by
    have h1 := hC1 i a z ha
    rw [show (1 : ℕ) - 2 = 0 from rfl, pow_zero, mul_one] at h1
    rw [← norm_iteratedFDeriv_one]
    change ‖iteratedFDeriv ℝ 1 (fun z : Space ↦ W h (a, z)) z‖ ≤ C₁
    rw [heq]
    exact h1
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hf.differentiable (by simp) z) (fun z _ ↦ hb z) (mem_univ y) (mem_univ x)

/-- Step 1 of the proof of Theorem 5, with the ramp of the formal proof: if the basic bracket
estimate fails for the realized graph coefficients (coefficient plateau `r - (r - 1) / 8`, as in
`exists_graph_join_realized_basic_carrier_obstruction`), then the normalized counterexample sequence
of that theorem has vanishing separated ramp error for every admissible scale schedule `N, A, Rr`,
every transition window `i` and every kernel radius `rK`, subject to the elementary requirements:
window separation (`1 ≤ K i`, `1 ≤ K i / (2 * Cb)`, i.e. `K i ≥ 2 Cb`, and `100 * Mm ≤ Cb`),
positive width (`0 < width i`) and `0 < rK`. All metric, potential, bracket and time-norm hypotheses
of `tendsto_graph_basic_ramp_error_pairing_of_compact_tests` are discharged. -/
theorem tendsto_graph_join_realized_basic_ramp_error
    {p : ℕ} (hp : 1 < p) (ho : Odd p)
    (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave)
    (base : Slow → ℝ) {L₁ L₂ δ a₀ r R ε w M t₀ h₀ b μ η : ℝ}
    {P g : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P g corr wave
      t₀ h₀ b μ)
    (hδ : 0 < δ) (hη : 0 < η) (hr : 1 < r) (hw : 0 < w) (hε : 0 < ε) :
    let L := graphTrialBallGraphChart eG
    let Q := graphTrialBallWaveChart eW
    let Pwave := P ∘ graphTrialBallFastAngle eW
    let Bext := trialBallCoefficientExtension eG 2060 R base
    let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
    let Uext := fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)
    let ψ (h : ℝ) (q : ST) := graphTrialIndependentSmoothedGraph L Bext Fext
      ((q.1 • rate, acousticScale h δ q.1), q)
    let Φ := fun h ↦ graphTrialSmoothedProfile Q Pwave Uext ∘ graphTrialClock rate h δ
    let r₀ := r - (r - 1) / 8
    let hr₀ : 0 < r₀ := by dsimp only [r₀]; linarith only [hr]
    let hr₀r : r₀ < r := by dsimp only [r₀]; linarith only [hr]
    let B := fun h i q ↦ graphGlobalDrift t₀ η hr₀ hr₀r (ψ h) q i
    let d := fun h ↦ graphGlobalMatrix t₀ η hr₀ hr₀r (ψ h)
    let W := fun h ↦ graphGlobalPotential t₀ η hr₀ hr₀r p (ψ h) (Φ h)
      (sourceScheduleScale h δ) (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)))
    let V := fun h ↦ graphJoinPhysicalPotential h δ (W h) (fun a ↦ (p : ℝ) * P a ^ (p - 1))
    let a := t₀ + 2 * η
    let ρ := r₀ + (r - 1) / 160
    let c := graphTrialDensityRate p δ + 100 * δ
    let U := weightedLevelCompactTests (Ioi a ×ˢ closedBall (0 : Space) ρ)
    (¬ ∃ hBasic > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ h ∈ Ioo (0 : ℝ) h₀, h < hBasic → ∀ u : U,
        adjointBracketNorm (levelCoordinateTest u) ≤ C *
          N₂ (levelCoordinateTest (physicalLevelOperator (B h) (d h) (V h) c u))) →
    ∃ (h : ℕ → ℝ) (u : ℕ → U) (cE Mm Djet : ℝ),
      (∀ n, h n ∈ Ioo (0 : ℝ) h₀ ∧ adjointBracketNorm (levelCoordinateTest (u n)) = 1) ∧
      Tendsto h atTop (𝓝 0) ∧ 0 < cE ∧ 1 ≤ Mm ∧ 1 ≤ Mm * Real.sqrt cE ∧ 1 ≤ Djet ∧
      ∀ (i : ℕ) {K width : ℕ → ℝ} {Cb rK : ℝ} {N A Rr : ℕ → ℝ},
        1 ≤ K i → 0 < width i → 1 ≤ K i / (2 * Cb) → 100 * Mm ≤ Cb → 0 < rK →
        (∀ n, 0 < N n) → Tendsto N atTop atTop → (∀ n, N n ≤ Real.log (1 / h n)) →
        (∀ n, 0 < Rr n) → (∀ n, N n ≤ Rr n ^ 2) →
        let τ := sourceTailMeasure a
        let lo := levelTransitionLo K width i
        let hi := levelTransitionHi K width i
        let H n := sourceScheduleScale (h n) δ
        let Qc n := levelMidpointHighCutoff rK (H n) (d (h n)) lo hi
        let wt n : ST → ℝ := u n
        let v n := Qc n (physicalLevelTimeDerivative (wt n))
        let Wc n (z : ST) : ℂ := wt n z
        let θ n := levelRamp (A n) (Rr n)
        let f n (z : ST) : ℂ := (((2 * deriv (θ n) z.1) * v n z -
          θ n z.1 * (Qc n (V (h n) * wt n) z - V (h n) z * Qc n (wt n) z) : ℝ) : ℂ)
        Tendsto (fun n ↦ ∫ z, f n z * Wc n z ∂τ) atTop (𝓝 0) := by
  intro L Q Pwave Bext Fext Uext ψ Φ r₀ hr₀ hr₀r B d W V a ρ c U hfail
  have ht₀ : 0 ≤ t₀ := by
    rcases hData with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, ht₀, _⟩
    exact ht₀
  have ha : 0 ≤ a := by dsimp only [a]; linarith only [ht₀, hη]
  obtain ⟨h, u, _, Dt, hs, ht, _, _, _, _, _, _, hE⟩ :=
    exists_graph_join_realized_basic_carrier_obstruction hp ho rate eG eW base hData
      hδ hη hr hw hε hfail
  obtain ⟨S, xExt, cE, Mm, D, Djet, hS, hc, hM, hcM, hδD, hDjet, hmet⟩ :=
    exists_graph_join_realized_ramp_metric_bounds rate eG eW base hData hδ hη hr₀ hr₀r hw hε
  obtain ⟨Lp, hLp, hpot⟩ :=
    exists_graph_join_realized_ramp_potential_lipschitz rate eG eW base hData hδ hη hr₀ hr₀r hw hε
  refine ⟨h, u, cE, Mm, Djet, fun n ↦ ⟨(hs n).1, (hs n).2.1⟩, ht, hc, hM, hcM, hDjet, ?_⟩
  intro i K width Cb rK N A Rr hK hwid hsep hCb hrK hN hNlim hNlog hRr hNR
  exact tendsto_graph_basic_ramp_error_pairing_of_compact_tests hS i hc hK hwid hsep hM hcM hCb
    hDjet hδ.le hrK hδD hLp ha (A := A) (h := h) (xExt := fun _ ↦ xExt)
    (g := fun n ↦ d (h n)) (V := fun n ↦ V (h n)) (u := u)
    (fun n ↦ (hs n).1.1) hN hNlim hNlog hRr hNR
    (fun n ↦ (hmet (h n) (hs n).1).1) (fun n ↦ (hmet (h n) (hs n).1).2.1)
    (fun n ↦ (hmet (h n) (hs n).1).2.2.1)
    (fun n a' _ ↦ (hmet (h n) (hs n).1).2.2.2.1 a')
    (fun n a' _ ↦ (hmet (h n) (hs n).1).2.2.2.2.1 a')
    (fun n a' ha' ↦ (hmet (h n) (hs n).1).2.2.2.2.2 a' ha')
    (fun n a' ha' ↦ (hpot (h n) (hs n).1).2 a' (ha.trans ha'.le))
    (fun n ↦ (hpot (h n) (hs n).1).1)
    (fun n ↦ (hs n).2.1.le) (fun n ↦ (hE n).2.2)

end NLW

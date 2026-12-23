module

public import NLW.Scalar.LevelGapRealizedGapCost
public import NLW.Scalar.LevelGapRealizedPotential

import NLW.Scalar.LevelGapHillMoments
import NLW.Scalar.LevelGapTransportErrorBounds
import NLW.Acoustic.GraphTrialUniformMetric
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Realized Hill costs for the level-gap rows

Proof of Lemma 9.4 (scalar level gap). We instantiate uniform Hill costs of `LevelGapUniformCosts`
for the realized graph data of `exists_forward_blowup_of_periodic_graph_base_punctured`: the
physical Hill amplitude envelopes come from `exists_graph_join_realized_physical_hill_budgets` and
the projected/separated row budgets from `exists_graph_join_realized_hill_row_mass_cost`. All
constants are chosen before `h`, the schedule and the time.

Supplied: the differentiated-weight, ordered Hill and slow Hill costs.

Not supplied here: the spatial jets of the slow entries `levelGapSlowEntry`
(they enter the slow cost as budgets `Ls`, `Ds`), the generator moments of the
ordered row (budgets `Lg`, `Dg`), the transport-commutator cost (it needs product
moments of a Hill envelope and the realized drift density
`levelGapDriftDensity`), and the assembly of `GapCost`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace SchwartzMap Matrix.Norms.Elementwise

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space
local notation "Σ" => (volume + Measure.dirac (0 : Space))
local notation "Sc" => 𝓢(Space, ℂ)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "GapL²" => WithLp 2 (L² × L²)
local notation "T" => Lp.fourierTransformₗᵢ Space ℂ

private theorem levelGapRealizedHillCosts_integral_le {f g : Space → ℝ} (hf : Measurable f)
    (h0 : ∀ z, 0 ≤ f z) (hfg : ∀ z, f z ≤ g z) (hg : Integrable g Σ) :
    Integrable f Σ ∧ (∫ z, f z ∂Σ) ≤ ∫ z, g z ∂Σ := by
  have hi : Integrable f Σ := hg.mono' hf.aestronglyMeasurable
    (.of_forall fun z ↦ by rw [Real.norm_of_nonneg (h0 z)]; exact hfg z)
  exact ⟨hi, integral_mono hi hg hfg⟩

private theorem levelGapRealizedHillCosts_sum_moment {ι : Type*} [Fintype ι]
    {E : ι → Space → ℝ} (k : ℕ) {B : ℝ}
    (hi : ∀ e, Integrable (fun z ↦ E e z * (1 + ‖z‖) ^ k) Σ)
    (hb : ∀ e, (∫ z, E e z * (1 + ‖z‖) ^ k ∂Σ) ≤ B) :
    Integrable (fun z ↦ (∑ e, E e z) * (1 + ‖z‖) ^ k) Σ ∧
      (∫ z, (∑ e, E e z) * (1 + ‖z‖) ^ k ∂Σ) ≤ Fintype.card ι * B := by
  have hfun : (fun z ↦ (∑ e, E e z) * (1 + ‖z‖) ^ k) =
      fun z ↦ ∑ e, E e z * (1 + ‖z‖) ^ k := funext fun z ↦ Finset.sum_mul _ _ _
  rw [hfun]
  refine ⟨integrable_finsetSum _ fun e _ ↦ hi e, ?_⟩
  rw [integral_finsetSum _ fun e _ ↦ hi e]
  refine (Finset.sum_le_sum fun e _ ↦ hb e).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

/-- The entries of the realized extended metric are jointly smooth for every
`h ∈ (0, hTrial)`. -/
theorem contDiff_graph_join_realized_metric
    {p : ℕ} (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave)
    (base : Slow → ℝ) {L₁ L₂ δ a₀ r R ε w M t₀ hTrial bTrial μ η : ℝ}
    {P v : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P v corr wave
      t₀ hTrial bTrial μ)
    (hη : 0 < η) (hr : 1 < r) (hw : 0 < w) (hε : 0 < ε) :
    let L := graphTrialBallGraphChart eG
    let Bext := trialBallCoefficientExtension eG 2060 R base
    let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
    let ψ (h : ℝ) (q : ST) := graphTrialIndependentSmoothedGraph L Bext Fext
      ((q.1 • rate, acousticScale h δ q.1), q)
    let Rcoeff := r - (r - 1) / 8
    let hrCoeff : 0 < Rcoeff := by dsimp only [Rcoeff]; linarith only [hr]
    let hrCoeffR : Rcoeff < r := by dsimp only [Rcoeff]; linarith only [hr]
    let d := fun h ↦ graphGlobalMatrix t₀ η hrCoeff hrCoeffR (ψ h)
    ∀ h ∈ Ioo (0 : ℝ) hTrial, ∀ i j, ContDiff ℝ ∞ (d h i j) := by
  intro L Bext Fext ψ Rcoeff hrCoeff hrCoeffR d h hh i j
  rcases hData with ⟨_, _, hP₀, hv₀, hP, hv, _, _, hleast, _, _, _, _, _, _, _, _,
    _, _, _, _, hG103, hG103bd, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrealize⟩
  obtain ⟨_, _, D, hD, hbound⟩ := exists_graph_trial_uniform_metric_bounds rate L hη hrCoeff
    hrCoeffR (half_pos hw) (half_pos hε) (fun h hh ↦ (hrealize h hh).2.1) hG103 hG103bd
  obtain ⟨_, _, graph, hrad, hgap, hmin, _, _, _, _, hψ, _⟩ := hrealize h hh
  obtain ⟨-, hg, -⟩ := hbound h hh graph hrad hmin.ge hgap.ge hψ
  change graph.ψ = ψ h at hψ
  rw [hψ] at hg
  exact hg i j

/-- Proof of Lemma 9.4 (scalar level gap): the differentiated-weight row cost of
`exists_uniform_level_gap_differentiated_weight_cost` for the realized graph, with the test-profile
Hill entries on the actual metric slices. The envelope moments come from
`exists_graph_join_realized_physical_hill_budgets`, the row budgets from
`exists_graph_join_realized_hill_row_mass_cost`. The exterior point `x₀` and the cost `D` are fixed
before `h`, the schedule and the time. Remaining hypotheses: the Weyl identification `Q`, the drift,
test and time-derivative slice identifications, and the angular band condition of the cutoff window.
-/
theorem exists_graph_join_realized_differentiated_weight_cost
    {p : ℕ} (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave)
    (base : Slow → ℝ) {L₁ L₂ δ a₀ r R ε w M t₀ hTrial bTrial μ η : ℝ}
    {P v : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P v corr wave
      t₀ hTrial bTrial μ)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hr : 1 < r) (hw : 0 < w) (hε : 0 < ε)
    {V : ℝ → ℝ} {Mh : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {χ : ℝ → ℝ} {l u : ℝ}
    (hl : 0 < l) (hlu : l ≤ u)
    (hprof : ∀ j, ContDiff ℝ ∞ (levelGapProfiles V Mh χ j))
    (hper : ∀ j v, Function.Periodic (fun θ ↦ levelGapProfiles V Mh χ j (v, θ)) Real.pi)
    (hχ : ∀ k ∉ Icc l u, χ k = 0)
    {K : ℕ → ℝ} {C γ : ℝ} (hC : 2 ≤ C) (hK : ∀ i, 2 < K i / C)
    (hsep : ∀ j k, j < k → 2 * C ^ 2 * K j < K k) :
    let L := graphTrialBallGraphChart eG
    let Bext := trialBallCoefficientExtension eG 2060 R base
    let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
    let ψ (h : ℝ) (q : ST) := graphTrialIndependentSmoothedGraph L Bext Fext
      ((q.1 • rate, acousticScale h δ q.1), q)
    let Rcoeff := r - (r - 1) / 8
    let hrCoeff : 0 < Rcoeff := by dsimp only [Rcoeff]; linarith only [hr]
    let hrCoeffR : Rcoeff < r := by dsimp only [Rcoeff]; linarith only [hr]
    let d := fun h ↦ graphGlobalMatrix t₀ η hrCoeff hrCoeffR (ψ h)
    let B := fun h i q ↦ graphGlobalDrift t₀ η hrCoeff hrCoeffR (ψ h) q i
    ∃ (x₀ : Space) (D : ℕ → ℕ → ℝ), (∀ i n, 0 ≤ D i n) ∧
      ∀ h ∈ Ioo (0 : ℝ) hTrial, ∀ {A widths : ℕ → ℝ}, (∀ j, 0 < widths j) → (∀ j, 0 ≤ A j) →
      ∀ (hsched : Tendsto (fun j ↦ A j - Real.sqrt (A j)) atTop atTop) {a : ℝ},
      h ≤ 1 → 0 ≤ a → 1 ≤ Real.log (sourceScheduleScale h δ a)⁻¹ →
      ∀ (i : ℕ), 1 ≤ A i → ∀ {vv : ScalarCoordinates 3 → ℂ}, ContDiff ℝ ∞ vv →
      ∀ (b : Fin 3 → Sc) (s st U : Sc),
      (∀ j y, b j y = (B h j (a, y) : ℂ)) →
      (∀ y, s y = vv (scalarSliceMap a y)) →
      (∀ y, st y = scalarTimeDeriv vv (scalarSliceMap a y)) →
      ∀ (θ : ℝ → ℝ) (Q : Fin 2 → Fin 2 → L² →L[ℂ] L²),
      let Hs := sourceScheduleScale h δ
      let H := Hs a
      let g := fun z : ST ↦ levelScheduleMetric (d h) z.1 z.2
      (∀ y ξ, levelGapAngularRadius (g (a, y)) H ξ ∈ Icc l u →
        ξ ∈ annularBand H (K i) (C / 2)) →
      (∀ k k' f, Q k k' f =ᵐ[volume]
        weylFourierOp Σ (levelGapPhysicalAmplitude V Mh χ 0 g Hs θ x₀ k k' a) f) →
      let levels := sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hsched a
      let n := levels.card
      let Δ := fun j ↦ smoothStageIncrement A widths δ j a
      let F := smoothLevel γ (δ / 32) A widths i
      let rr := levelRamp (A i) (Real.sqrt (A i))
      let z : GapL² := WithLp.toLp 2 ((((H⁻¹ : ℝ) : ℂ) • s : Sc).toLp 2 volume,
        (st + adjointSpatialDriftSlice b s).toLp 2 volume)
      let X := annularTailX levels K Δ (γ * a) C H (T (s.toLp 2 volume)) (T (st.toLp 2 volume))
      let Y := annularTailY levels K Δ (γ * a) C H (T (U.toLp 2 volume))
      let W' := (2 * rr a * deriv rr a - rr a ^ 2 * (2 * deriv F a + δ / 2)) *
        (Real.exp (-2 * F a) * H ^ (1 / 2 : ℝ))
      |W' * inner ℝ z (levelGapWeylBlock Q z)| ≤
        D i n * (H ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)) := by
  intro L Bext Fext ψ Rcoeff hrCoeff hrCoeffR d B
  have hsprof : ∀ j, ∀ v ∉ Icc l u, ∀ θ, levelGapProfiles V Mh χ j (v, θ) = 0 :=
    fun j v hv θ ↦ levelGapProfiles_eq_zero_of_cutoff_zero (hχ v hv) j θ
  have hdg := contDiff_graph_join_realized_metric rate eG eW base hData hη hr hw hε
  obtain ⟨x₀, Lh, Dh, hLh, hDh, hbud⟩ := exists_graph_join_realized_physical_hill_budgets
    rate eG eW base hData hδ hη hr hw hε hl hlu hprof hper hsprof
  obtain ⟨M₀, Loc, Far, hM₀, hLoc, hFar, hrow⟩ := exists_graph_join_realized_hill_row_mass_cost
    rate eG eW base hData hδ hη hr hw hε (show 1 ≤ C by linarith only [hC]) hK hsep
  have hCp : 0 < C := by linarith only [hC]
  have hKp (i : ℕ) : 0 < K i := (div_pos_iff_of_pos_right hCp).mp (two_pos.trans (hK i))
  let mm (n : ℕ) := 2 * (2 * n + 20)
  have hcost (n : ℕ) := exists_uniform_level_gap_differentiated_weight_cost (γ := γ) hKp
    (show 1 ≤ C / 2 by linarith only [hC]) hδ
    (show 0 ≤ 4 * Lh (mm n) by have := hLh (mm n); positivity) hFar
    (c := fun m ↦ 4 * Dh m) (fun m ↦ by have := hDh m; positivity) hLoc
  choose Dn hDn hcost using hcost
  refine ⟨x₀, fun i n ↦ Dn n i n, fun i n ↦ hDn n i n, ?_⟩
  intro h hh A widths ht hA hsched a hh₁ ha hlog i hAi vv hv b s st U hb hs₁ hst θ Q Hs H g
    hband hQ levels n Δ F rr z X Y W'
  have hHp : 0 < H := mul_pos hh.1 (Real.exp_pos _)
  have hH₁ : H ≤ 1 := (mul_le_of_le_one_right hh.1.le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) ha))).trans hh₁
  obtain ⟨hloc, hfar, -⟩ := hrow h hh ht hA hsched hh₁ ha hlog γ i hv b s st U hb hs₁ hst
  have he := fun e : Fin 2 × Fin 2 ↦ hbud (mm n) h hh a ha hH₁ θ 0 e.1 e.2
  dsimp only at he
  choose E hEm hE0 hEq _ hi0 hb0 hi1 hb1 using he
  let q := fun k k' ↦ levelGapPhysicalAmplitude V Mh χ 0 g Hs θ x₀ k k' a
  let Es (x : Space) := ∑ e, E e x
  have hEsm : Measurable Es := Finset.measurable_fun_sum _ fun e _ ↦ hEm e
  have hEs0 (x : Space) : 0 ≤ Es x := Finset.sum_nonneg fun e _ ↦ hE0 e x
  have hcard : (Fintype.card (Fin 2 × Fin 2) : ℝ) = 4 := by norm_num [Fintype.card_prod]
  obtain ⟨hlowi, hlowb⟩ := levelGapRealizedHillCosts_sum_moment 5 hi0 hb0
  obtain ⟨hhii, hhib⟩ := levelGapRealizedHillCosts_sum_moment _ hi1 hb1
  rw [hcard] at hlowb hhib
  obtain ⟨hEi, hE₀⟩ := levelGapRealizedHillCosts_integral_le hEsm hEs0
    (fun x ↦ le_mul_of_one_le_right (hEs0 x)
      (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x)))) hlowi
  obtain ⟨hEn, hE₁⟩ := levelGapRealizedHillCosts_integral_le
    ((continuous_norm.measurable.pow_const _).mul hEsm)
    (fun x ↦ mul_nonneg (pow_nonneg (norm_nonneg x) _) (hEs0 x))
    (fun x ↦ by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg x) (le_add_of_nonneg_left zero_le_one) _) (hEs0 x))
    hhii
  have hqm (k k' : Fin 2) : Measurable (Function.uncurry (q k k')) :=
    measurable_physical_hill_profile_amplitude hl 0 (hprof 0) (hsprof 0) (hdg h hh) a Hs θ
      x₀ k k'
  have hqb (k k' : Fin 2) (x ξ : Space) : q k k' x ξ ≠ 0 →
      ξ ∈ annularBand H (K i) (C / 2) := by
    intro hq
    by_contra hξ
    have hk : ∀ y, levelGapAngularRadius (g (a, y)) (Hs a) ξ ∉ Icc l u :=
      fun y hy ↦ hξ (hband y ξ hy)
    exact hq (levelGapPhysicalAmplitude_eq_zero (V := V) (S := Mh) (j := 0) (B := g) (H := Hs)
      (θ := θ) (t := a) hχ hk x₀ k k' x)
  have hqE (k k' : Fin 2) (x ξ : Space) : ‖q k k' x ξ‖ ≤ Es x :=
    (hEq (k, k') x ξ).trans (Finset.single_le_sum (fun e _ ↦ hE0 e x) (Finset.mem_univ _))
  exact hcost n A widths i n a H hAi hHp hH₁ Q q Es z (H ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2))
    hQ hqm hqb hEsm hqE hEi (hE₀.trans (by rw [mul_comm] ; linarith only [hlowb]))
    hEn (hE₁.trans (hhib.trans_eq (by ring))) hloc hfar

private theorem levelGapRealizedHillCosts_loc_sq {w a b B : ℝ} (hw : 0 ≤ w) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (h : w * (a + b) ^ 2 ≤ B) : w * (a ^ 2 + b ^ 2) ≤ B := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hw) h
  nlinarith [mul_nonneg ha hb]

/-- Proof of Lemma 9.4 (scalar level gap): the ordered Hill cost of
`exists_uniform_level_gap_ordered_hill_cost` (loss ten) for the realized graph. The profile moments
come from `exists_graph_join_realized_ordered_hill_profile_budgets` and the row budgets from
`exists_graph_join_realized_hill_row_mass_cost`; the stage index of the ordered row is `n + 1` for
`n` active levels. The generator moments are an input with budgets `Lg`, `Dg` fixed before `h`.
Remaining hypotheses are Weyl and slice identifications and the angular band condition. -/
theorem exists_graph_join_realized_ordered_hill_cost
    {p : ℕ} (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave)
    (base : Slow → ℝ) {L₁ L₂ δ a₀ r R ε w M t₀ hTrial bTrial μ η : ℝ}
    {P v : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P v corr wave
      t₀ hTrial bTrial μ)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hr : 1 < r) (hw : 0 < w) (hε : 0 < ε)
    {V : ℝ → ℝ} {Mh : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {χ : ℝ → ℝ} {l u : ℝ}
    (hl : 0 < l) (hlu : l ≤ u)
    (hprof : ∀ j, ContDiff ℝ ∞ (levelGapProfiles V Mh χ j))
    (hper : ∀ j v, Function.Periodic (fun θ ↦ levelGapProfiles V Mh χ j (v, θ)) Real.pi)
    (hχ : ∀ k ∉ Icc l u, χ k = 0)
    {K : ℕ → ℝ} {C : ℝ} (hC : 2 ≤ C) (hK : ∀ i, 2 < K i / C)
    (hsep : ∀ j k, j < k → 2 * C ^ 2 * K j < K k)
    {Lg Dg : ℕ → ℕ → ℝ} (hLg : ∀ i n, 0 ≤ Lg i n) (hDg : ∀ i n, 0 ≤ Dg i n) :
    let L := graphTrialBallGraphChart eG
    let Bext := trialBallCoefficientExtension eG 2060 R base
    let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
    let ψ (h : ℝ) (q : ST) := graphTrialIndependentSmoothedGraph L Bext Fext
      ((q.1 • rate, acousticScale h δ q.1), q)
    let Rcoeff := r - (r - 1) / 8
    let hrCoeff : 0 < Rcoeff := by dsimp only [Rcoeff]; linarith only [hr]
    let hrCoeffR : Rcoeff < r := by dsimp only [Rcoeff]; linarith only [hr]
    let d := fun h ↦ graphGlobalMatrix t₀ η hrCoeff hrCoeffR (ψ h)
    let B := fun h i q ↦ graphGlobalDrift t₀ η hrCoeff hrCoeffR (ψ h) q i
    ∃ (x₀ : Space) (Cost : ℕ → ℕ → ℝ), (∀ i n, 0 ≤ Cost i n) ∧
      ∀ h ∈ Ioo (0 : ℝ) hTrial, ∀ {A widths : ℕ → ℝ}, (∀ j, 0 < widths j) → (∀ j, 0 ≤ A j) →
      ∀ (hsched : Tendsto (fun j ↦ A j - Real.sqrt (A j)) atTop atTop) {a : ℝ},
      h ≤ 1 → 0 ≤ a → 1 ≤ Real.log (sourceScheduleScale h δ a)⁻¹ →
      ∀ (γ : ℝ) (i : ℕ) {vv : ScalarCoordinates 3 → ℂ}, ContDiff ℝ ∞ vv →
      ∀ (b : Fin 3 → Sc) (s st U : Sc),
      (∀ j y, b j y = (B h j (a, y) : ℂ)) →
      (∀ y, s y = vv (scalarSliceMap a y)) →
      (∀ y, st y = scalarTimeDeriv vv (scalarSliceMap a y)) →
      ∀ (θ : ℝ → ℝ) (g₀ : Fin 3 → Fin 3 → ℂ) (g₁ : Fin 3 → Fin 3 → Sc)
        (Q Chi Rk : Fin 2 → Fin 2 → L² →L[ℂ] L²) (f : Fin 2 → Sc) (Az AstarQz : GapL²)
        (pp : Fin 4 → GapL²),
      let Hs := sourceScheduleScale h δ
      let H := Hs a
      let g := fun z : ST ↦ levelScheduleMetric (d h) z.1 z.2
      let levels := sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hsched a
      let n := levels.card
      let m : ℕ := 4 * (n + 1 + 3) + 10
      let ah := annularHillMatrixKernel H (V (θ a)) g₀ g₁
      let W := fun j ↦ levelGapPhysicalMatrixKernel (levelGapPhysicalProfile V Mh χ j g Hs θ a) x₀
      (∀ y ξ, levelGapAngularRadius (g (a, y)) H ξ ∈ Icc l u →
        ξ ∈ annularBand H (K i) (C / 2)) →
      (∀ k j f, Q k j f =ᵐ[volume] weylFourierOp Σ (fun x ξ ↦ (W 0).amplitude x ξ k j) f) →
      (∀ k j f, Chi k j f =ᵐ[volume] weylFourierOp Σ (fun x ξ ↦ (W 1).amplitude x ξ k j) f) →
      (∀ k j f, Rk k j f =ᵐ[volume] weylFourierOp Σ (fun x ξ ↦ (W 2).amplitude x ξ k j) f) →
      (∃ E : Space → ℝ, Measurable E ∧ (∀ x, 0 ≤ E x) ∧
        (∀ k j x ξ, ‖ah.amplitude x ξ k j‖ ≤ E x * (1 + H * ‖ξ‖) ^ 2) ∧
        (∀ k j x ξ ζ, ‖ah.amplitude x ξ k j - ah.amplitude x ζ k j‖ ≤
          H * E x * (1 + H * ‖ξ‖ + H * ‖ζ‖) ^ 2 * ‖ξ - ζ‖) ∧
        Integrable (fun x ↦ E x * (1 + ‖x‖) ^ 5) Σ ∧
        (∫ x, E x * (1 + ‖x‖) ^ 5 ∂Σ) ≤ Lg i (n + 1) ∧
        Integrable (fun x ↦ E x * (1 + ‖x‖) ^ (m + 5)) Σ ∧
        (∫ x, E x * (1 + ‖x‖) ^ (m + 5) ∂Σ) ≤ Dg i (n + 1) * H ^ (-((m : ℝ) + 10) / 2)) →
      let z : GapL² := WithLp.toLp 2 ((((H⁻¹ : ℝ) : ℂ) • s : Sc).toLp 2 volume,
        (st + adjointSpatialDriftSlice b s).toLp 2 volume)
      (∀ j, (T (physicalGapRow z j) : L²) =ᵐ[volume] f j) →
      (∀ j, (T (physicalGapRow Az j) : L²) =ᵐ[volume] ah.action (fun k ↦ f k) j) →
      (∀ j, (T (physicalGapRow AstarQz j) : L²) =ᵐ[volume]
        ah.adjoint.action ((W 0).action (fun k ↦ f k)) j) →
      (∀ q k, (T (physicalGapRow (pp q) k) : L²) =ᵐ[volume]
        (gapOrderedFactors ah (W 0) (W 1) (W 2) q).1.principalProductAction
          (gapOrderedFactors ah (W 0) (W 1) (W 2) q).2 (fun j ↦ f j) k) →
      let Δ := fun j ↦ smoothStageIncrement A widths δ j a
      let F := smoothLevel γ (δ / 32) A widths i a
      let rr := levelRamp (A i) (Real.sqrt (A i)) a
      let X := annularTailX levels K Δ (γ * a) C H (T (s.toLp 2 volume)) (T (st.toLp 2 volume))
      let Y := annularTailY levels K Δ (γ * a) C H (T (U.toLp 2 volume))
      |(rr ^ 2 * Real.exp (-2 * F) * H ^ (1 / 2 : ℝ)) * H⁻¹ *
        (inner ℝ z (AstarQz - pp 0) + inner ℝ z (levelGapWeylBlock Q Az - pp 1) -
          inner ℝ z ((levelGapWeylBlock Chi).adjoint (levelGapWeylBlock Chi z) - pp 2) -
          inner ℝ z ((levelGapWeylBlock Rk).adjoint (levelGapWeylBlock Rk z) - pp 3))| ≤
        Cost i (n + 1) * (H ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)) := by
  intro L Bext Fext ψ Rcoeff hrCoeff hrCoeffR d B
  have hsprof : ∀ j, ∀ v ∉ Icc l u, ∀ θ, levelGapProfiles V Mh χ j (v, θ) = 0 :=
    fun j v hv θ ↦ levelGapProfiles_eq_zero_of_cutoff_zero (hχ v hv) j θ
  have hdg := contDiff_graph_join_realized_metric rate eG eW base hData hη hr hw hε
  obtain ⟨x₀, Lo, Do, hLo, hDo, hbud⟩ := exists_graph_join_realized_ordered_hill_profile_budgets
    rate eG eW base hData hδ hη hr hw hε hl hlu hprof hper hsprof
  obtain ⟨M₀, Loc, Far, hM₀, hLoc, hFar, hrow⟩ := exists_graph_join_realized_hill_row_mass_cost
    rate eG eW base hData hδ hη hr hw hε (show 1 ≤ C by linarith only [hC]) hK hsep
  have hCp : 0 < C := by linarith only [hC]
  have hKp (i : ℕ) : 0 < K i := (div_pos_iff_of_pos_right hCp).mp (two_pos.trans (hK i))
  obtain ⟨Cost, hCost, hcost⟩ := exists_uniform_level_gap_ordered_hill_cost
    (L := fun i n ↦ Lo n + Lg i n) (D := fun i n ↦ Do n + Dg i n)
    (Loc := fun i n ↦ Loc i (n - 1)) (Far := fun _ _ ↦ 8 * (1 + M₀) ^ 2) hKp
    (show 1 ≤ C / 2 by linarith only [hC])
    (fun i n ↦ add_nonneg (hLo n) (hLg i n)) (fun i n ↦ add_nonneg (hDo n) (hDg i n))
    (fun i n ↦ hLoc i _) (fun _ _ ↦ by positivity) 10
  simp only [Nat.cast_ofNat] at hcost
  refine ⟨x₀, Cost, hCost, ?_⟩
  intro h hh A widths ht hA hsched a hh₁ ha hlog γ i vv hv b s st U hb hs₁ hst θ g₀ g₁ Q Chi Rk
    f Az AstarQz pp Hs H g levels n m ah W hband hQ hChi hR hgen z hz hAz hstar hp Δ F rr X Y
  have hHp : 0 < H := mul_pos hh.1 (Real.exp_pos _)
  have hH₁ : H ≤ 1 := (mul_le_of_le_one_right hh.1.le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) ha))).trans hh₁
  obtain ⟨hloc, -, hfar⟩ := hrow h hh ht hA hsched hh₁ ha hlog γ i hv b s st U hb hs₁ hst
  have hloc' := levelGapRealizedHillCosts_loc_sq (by positivity) (norm_nonneg _) (norm_nonneg _)
    hloc
  have hS : 0 ≤ H ^ (-((m : ℝ) + 10) / 2) := Real.rpow_nonneg hHp.le _
  have hgen' : ∃ E : Space → ℝ, Measurable E ∧ (∀ x, 0 ≤ E x) ∧
      (∀ k j x ξ, ‖ah.amplitude x ξ k j‖ ≤ E x * (1 + H * ‖ξ‖) ^ 2) ∧
      (∀ k j x ξ ζ, ‖ah.amplitude x ξ k j - ah.amplitude x ζ k j‖ ≤
        H * E x * (1 + H * ‖ξ‖ + H * ‖ζ‖) ^ 2 * ‖ξ - ζ‖) ∧
      Integrable (fun x ↦ E x * (1 + ‖x‖) ^ 5) Σ ∧
      (∫ x, E x * (1 + ‖x‖) ^ 5 ∂Σ) ≤ Lo (n + 1) + Lg i (n + 1) ∧
      Integrable (fun x ↦ E x * (1 + ‖x‖) ^ (m + 5)) Σ ∧
      (∫ x, E x * (1 + ‖x‖) ^ (m + 5) ∂Σ) ≤
        (Do (n + 1) + Dg i (n + 1)) * H ^ (-((m : ℝ) + 10) / 2) := by
    obtain ⟨E, hEm, hE0, h1, h2, hi0, hb0, hi1, hb1⟩ := hgen
    exact ⟨E, hEm, hE0, h1, h2, hi0, hb0.trans (le_add_of_nonneg_left (hLo _)), hi1,
      hb1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hDo _)) hS)⟩
  have hprof' (vi : Fin 3) (k j : Fin 2) : ∃ E : Space → ℝ, Measurable E ∧ (∀ x, 0 ≤ E x) ∧
      (∀ x ξ, ‖(W vi).amplitude x ξ k j‖ ≤ E x) ∧
      (∀ x ξ ζ, ‖(W vi).amplitude x ξ k j - (W vi).amplitude x ζ k j‖ ≤ H * E x * ‖ξ - ζ‖) ∧
      Integrable (fun x ↦ E x * (1 + ‖x‖) ^ 5) Σ ∧
      (∫ x, E x * (1 + ‖x‖) ^ 5 ∂Σ) ≤ Lo (n + 1) + Lg i (n + 1) ∧
      Integrable (fun x ↦ E x * (1 + ‖x‖) ^ (m + 5)) Σ ∧
      (∫ x, E x * (1 + ‖x‖) ^ (m + 5) ∂Σ) ≤
        (Do (n + 1) + Dg i (n + 1)) * H ^ (-((m : ℝ) + 10) / 2) := by
    obtain ⟨E, hEm, hE0, h1, h2, hi0, hb0, hi1, hb1⟩ := hbud (n + 1) h hh a ha hH₁ θ vi k j
    exact ⟨E, hEm, hE0, h1, h2, hi0, hb0.trans (le_add_of_nonneg_right (hLg _ _)), hi1,
      hb1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hDg _ _)) hS)⟩
  have hW (vi : Fin 3) (k j : Fin 2) :
      Measurable (Function.uncurry fun x ξ ↦ (W vi).amplitude x ξ k j) :=
    measurable_physical_hill_profile_amplitude hl vi (hprof vi) (hsprof vi) (hdg h hh) a Hs θ
      x₀ k j
  have hr2 := (levelRamp_sq_le_one (A i) (Real.sqrt (A i)) a).2
  refine hcost i (n + 1) (V := V) (S := Mh) (χ := χ) (g := g) (H := Hs) (θ := θ) (t := a)
    (l := l) (u := u) (F := F) (r := rr) (X := X) (Y := Y)
    hHp hH₁ hr2 hχ hband x₀ g₀ g₁ Q Chi Rk f z Az AstarQz pp
    hQ hChi hR hW hgen' hprof' hz hAz hstar hp ?_ hfar
  show _ ≤ Loc i (n + 1 - 1) * _
  rw [Nat.add_sub_cancel]
  exact hloc'

/-- Proof of Lemma 9.4 (scalar level gap): the slow Hill cost of
`exists_uniform_level_gap_slow_hill_cost` for the realized graph, with the row budgets of
`exists_graph_join_realized_hill_row_mass_cost` (stage index `n + 1` for `n` active levels). The
spatial jets of the slow entries are *not* derived here: they enter with a compact set `Us` and
budgets `Ls`, `Ds` fixed before `h`, the schedule and the time. -/
theorem exists_graph_join_realized_slow_hill_cost
    {p : ℕ} (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave)
    (base : Slow → ℝ) {L₁ L₂ δ a₀ r R ε w M t₀ hTrial bTrial μ η : ℝ}
    {P v : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P v corr wave
      t₀ hTrial bTrial μ)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hr : 1 < r) (hw : 0 < w) (hε : 0 < ε)
    {K : ℕ → ℝ} {C : ℝ} (hC : 2 ≤ C) (hK : ∀ i, 2 < K i / C)
    (hsep : ∀ j k, j < k → 2 * C ^ 2 * K j < K k)
    {Us : Set Space} (hUs : IsCompact Us) {Ls : ℕ → ℝ} {Ds : ℕ → ℕ → ℝ}
    (hLs : ∀ i, 0 ≤ Ls i) (hDs : ∀ i n, 0 ≤ Ds i n) :
    let L := graphTrialBallGraphChart eG
    let Bext := trialBallCoefficientExtension eG 2060 R base
    let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
    let ψ (h : ℝ) (q : ST) := graphTrialIndependentSmoothedGraph L Bext Fext
      ((q.1 • rate, acousticScale h δ q.1), q)
    let Rcoeff := r - (r - 1) / 8
    let hrCoeff : 0 < Rcoeff := by dsimp only [Rcoeff]; linarith only [hr]
    let hrCoeffR : Rcoeff < r := by dsimp only [Rcoeff]; linarith only [hr]
    let d := fun h ↦ graphGlobalMatrix t₀ η hrCoeff hrCoeffR (ψ h)
    let B := fun h i q ↦ graphGlobalDrift t₀ η hrCoeff hrCoeffR (ψ h) q i
    ∃ Cost : ℕ → ℕ → ℝ, (∀ i n, 0 ≤ Cost i n) ∧
      ∀ h ∈ Ioo (0 : ℝ) hTrial, ∀ {A widths : ℕ → ℝ}, (∀ j, 0 < widths j) → (∀ j, 0 ≤ A j) →
      ∀ (hsched : Tendsto (fun j ↦ A j - Real.sqrt (A j)) atTop atTop) {a : ℝ},
      h ≤ 1 → 0 ≤ a → 1 ≤ Real.log (sourceScheduleScale h δ a)⁻¹ →
      ∀ (γ : ℝ) (i : ℕ) {vv : ScalarCoordinates 3 → ℂ}, ContDiff ℝ ∞ vv →
      ∀ (b : Fin 3 → Sc) (s st U : Sc),
      (∀ j y, b j y = (B h j (a, y) : ℂ)) →
      (∀ y, s y = vv (scalarSliceMap a y)) →
      (∀ y, st y = scalarTimeDeriv vv (scalarSliceMap a y)) →
      ∀ {S : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {χ : ℝ → ℝ} {l u : ℝ} (θ : ℝ → ℝ),
      (∀ k ∉ Icc l u, χ k = 0) →
      ∀ (y₀ : Space) (Q : Fin 2 → Fin 2 → L² →L[ℂ] L²),
      let Hs := sourceScheduleScale h δ
      let H := Hs a
      let g := fun z : ST ↦ levelScheduleMetric (d h) z.1 z.2
      let levels := sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hsched a
      let n := levels.card
      let pq := 2 * (n + 1 + 3) + 5
      let f (ij : Fin 2 × Fin 2) := levelGapSlowEntry S χ g Hs θ a ij.1 ij.2
      let q k j := levelGapShiftAmplitude (f (k, j)) (f (k, j) y₀)
      (∀ y ξ, levelGapAngularRadius (g (a, y)) H ξ ∈ Icc l u →
        ξ ∈ annularBand H (K i) (C / 2)) →
      (∀ ij, ContDiff ℝ ∞ (Function.uncurry (f ij))) →
      (∀ ij ξ, tsupport (fun y ↦ f ij y ξ - f ij y₀ ξ) ⊆ Us) →
      (∀ ij j, j ≤ 10 → ∀ y ξ,
        ‖iteratedFDeriv ℝ j (fun x ↦ f ij x ξ - f ij y₀ ξ) y‖ ≤ Ls i) →
      (∀ ij j, j ≤ 2 * (pq + 5) → ∀ y ξ,
        ‖iteratedFDeriv ℝ j (fun x ↦ f ij x ξ - f ij y₀ ξ) y‖ ≤
          Ds i (n + 1) * H⁻¹ ^ (pq + 5)) →
      (∀ ij ξ, ‖f ij y₀ ξ‖ ≤ Ls i) → (∀ ij ξ, ‖f ij y₀ ξ‖ ≤ Ds i (n + 1) * H⁻¹ ^ (pq + 5)) →
      (∀ k j f, Q k j f =ᵐ[volume] weylFourierOp Σ (q k j) f) →
      let Δ := fun j ↦ smoothStageIncrement A widths δ j a
      let F := smoothLevel γ (δ / 32) A widths i a
      let rr := levelRamp (A i) (Real.sqrt (A i)) a
      let z : GapL² := WithLp.toLp 2 ((((H⁻¹ : ℝ) : ℂ) • s : Sc).toLp 2 volume,
        (st + adjointSpatialDriftSlice b s).toLp 2 volume)
      let X := annularTailX levels K Δ (γ * a) C H (T (s.toLp 2 volume)) (T (st.toLp 2 volume))
      let Y := annularTailY levels K Δ (γ * a) C H (T (U.toLp 2 volume))
      |(rr ^ 2 * Real.exp (-2 * F) * H ^ (1 / 2 : ℝ)) * inner ℝ z (levelGapWeylBlock Q z)| ≤
        Cost i (n + 1) * (H ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)) := by
  intro L Bext Fext ψ Rcoeff hrCoeff hrCoeffR d B
  obtain ⟨M₀, Loc, Far, hM₀, hLoc, hFar, hrow⟩ := exists_graph_join_realized_hill_row_mass_cost
    rate eG eW base hData hδ hη hr hw hε (show 1 ≤ C by linarith only [hC]) hK hsep
  have hCp : 0 < C := by linarith only [hC]
  have hKp (i : ℕ) : 0 < K i := (div_pos_iff_of_pos_right hCp).mp (two_pos.trans (hK i))
  obtain ⟨Cost, hCost, hcost⟩ := exists_uniform_level_gap_slow_hill_cost
    (L := Ls) (D := Ds) (Loc := fun i n ↦ Loc i (n - 1)) (Far := fun _ _ ↦ 8 * (1 + M₀) ^ 2)
    hKp (show 1 ≤ C / 2 by linarith only [hC]) hUs hLs hDs
    (fun i n ↦ hLoc i _) (fun _ _ ↦ by positivity)
  refine ⟨Cost, hCost, ?_⟩
  intro h hh A widths ht hA hsched a hh₁ ha hlog γ i vv hv b s st U hb hs₁ hst S χ l u θ hχ
    y₀ Q Hs H g levels n pq f q hband hsf hsU hlo hhi hel heh hQ Δ F rr z X Y
  have hHp : 0 < H := mul_pos hh.1 (Real.exp_pos _)
  have hH₁ : H ≤ 1 := (mul_le_of_le_one_right hh.1.le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) ha))).trans hh₁
  obtain ⟨hloc, -, hfar⟩ := hrow h hh ht hA hsched hh₁ ha hlog γ i hv b s st U hb hs₁ hst
  have hloc' := levelGapRealizedHillCosts_loc_sq (by positivity) (norm_nonneg _) (norm_nonneg _)
    hloc
  have hr2 := (levelRamp_sq_le_one (A i) (Real.sqrt (A i)) a).2
  refine hcost i (n + 1) (S := S) (χ := χ) (g := g) (H := Hs) (θ := θ) (t := a)
    (l := l) (u := u) (F := F) (r := rr) (X := X) (Y := Y)
    hHp hH₁ hr2 hχ hband y₀ Q z hsf hsU hlo hhi hel heh hQ ?_ hfar
  show _ ≤ Loc i (n + 1 - 1) * _
  rw [Nat.add_sub_cancel]
  exact hloc'

end NLW

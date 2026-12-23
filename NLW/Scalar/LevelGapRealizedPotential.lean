module

public import NLW.Scalar.LevelGapRealizedBudgets

import NLW.Scalar.BackwardCoefficientMoment
import NLW.Acoustic.GraphSourceCutoffs
import NLW.Acoustic.GraphTrialUniformMetric
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Normalized Fourier moments of the realized potential for the level-gap rows

Lemma 9.4 (scalar level gap). The lower-source row
`exists_uniform_level_gap_lower_source_slice_cost` needs, for the Schwartz potential slice `m` and
the exterior constant `c`, the two normalized moments `∫ ‖m₀‖ dΣ ≤ L₁` and `∫ ‖z‖ ^ n ‖m₀‖ dΣ ≤ D₁ N
* H ^ (-(n + 4) / 2)` with `n = 4 * (N + 3) + 8`, where `m₀` is the Fourier transform of `m` with
the atom `c` at the origin.

Here we prove:

* `exists_uniform_level_gap_potential_moment_constants`: on a fixed compact
  support, uniform bounds on the values and second jets together with scaled
  jets `J n * H ^ (-n / 2)` give these two moments with budgets fixed before `H`.
* `tsupport_graphGlobalPotential_slice_subset`: every spatial slice of the
  globally extended potential `graphGlobalPotential` (in particular of the
  realized potential `W h` of `exists_forward_blowup_of_periodic_graph_base_punctured`)
  is supported in the fixed compact support of `graphSourceCutoff`, for all
  `h`, all graph data and all times.
* `exists_uniform_graph_global_potential_moment_budgets`: the combination, for
  Schwartz representatives of the slices of `graphGlobalPotential`.
* `exists_graph_join_realized_lower_source_slice_cost` and
  `exists_graph_join_realized_hill_row_mass_cost`: the lower-source cost and the
  Hill row budgets `Loc`, `Far` for the realized drift, with the drift moment
  hypotheses discharged.

Not supplied here: the uniform (in `h`) scaled spatial jets of the realized
potential slices, which require a potential analogue of
`exists_graph_global_metric_joint_growth`; the slow-entry jets; and the
instantiation of the transport-commutator, differentiated-weight, slow and
ordered Hill costs.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "Sc" => 𝓢(Space, ℂ)
local notation "Σ" => (volume + Measure.dirac (0 : Space))

/-- The weighted Fourier mass of a Schwartz slice with an atom at the origin
is at most the Japanese-bracket moment of its Fourier transform plus the atom. -/
theorem level_gap_potential_atom_moment_le (m : Sc) (c : ℂ) (n : ℕ)
    (hi : Integrable (fun z ↦ japaneseBracket z ^ n * ‖(𝓕 m : Sc) z‖) volume) :
    (∫ z, ‖z‖ ^ n * ‖if z = 0 then c else (𝓕 m : Sc) z‖ ∂Σ) ≤
      (∫ z, japaneseBracket z ^ n * ‖(𝓕 m : Sc) z‖) + ‖c‖ := by
  let f (z : Space) := ‖z‖ ^ n * ‖if z = 0 then c else (𝓕 m : Sc) z‖
  have hz : ∀ᵐ z ∂(volume : Measure Space), z ≠ 0 := by
    apply ae_iff.mpr
    have he : {z : Space | ¬ z ≠ 0} = {0} := by ext z; simp
    rw [he]
    exact measure_singleton _
  have hfvol : Integrable f volume :=
    (SchwartzMap.integrable_pow_mul volume (𝓕 m : Sc) n).congr
      (hz.mono fun z hz ↦ by simp only [f, ite_eq_right hz])
  have hfdir : Integrable f (Measure.dirac 0) := integrable_dirac eNorm_lt_top
  change (∫ z, f z ∂Σ) ≤ _
  rw [integral_add_measure hfvol hfdir, integral_dirac]
  refine add_le_add (integral_mono_ae hfvol hi (hz.mono fun z hz ↦ ?_)) ?_
  · dsimp only [f]
    rw [ite_eq_right hz]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (norm_le_japaneseBracket z) n) (norm_nonneg _)
  · dsimp only [f]
    rw [ite_eq_left (rfl : (0 : Space) = 0), norm_zero]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ le_rfl zero_le_one)

/-- Compare (9.3), for Lemma 9.4: normalized potential moments for the lower-source row, with
budgets `L₁` and `D₁` fixed before the scale `H`. The inputs are a common compact support, uniform
bounds on the values and second jets, and scaled jets `J n * H ^ (-n / 2)`. The conclusion is in the
exact form of the potential hypotheses of `exists_uniform_level_gap_lower_source_slice_cost`. -/
theorem exists_uniform_level_gap_potential_moment_constants
    {K : Set Space} (hK : IsCompact K) {L Lc : ℝ} (hL : 0 ≤ L) (hLc : 0 ≤ Lc)
    {J : ℕ → ℝ} (hJ : ∀ n, 0 ≤ J n) :
    ∃ L₁ : ℝ, ∃ D₁ : ℕ → ℝ, 0 ≤ L₁ ∧ (∀ N, 0 ≤ D₁ N) ∧
      ∀ {H : ℝ}, 0 < H → H ≤ 1 → ∀ (m : Sc) (c : ℂ),
      tsupport (m : Space → ℂ) ⊆ K → ‖c‖ ≤ Lc →
      (∀ x, ‖m x‖ ≤ L) → (∀ x, ‖iteratedFDeriv ℝ 2 (m : Space → ℂ) x‖ ≤ L) →
      (∀ n x, ‖iteratedFDeriv ℝ n (m : Space → ℂ) x‖ ≤ J n * H ^ (-(n : ℝ) / 2)) →
      let m₀ (z : Space) := if z = 0 then c else (𝓕 m : Sc) z
      (∫ z, ‖m₀ z‖ ∂Σ) ≤ L₁ ∧
      ∀ N : ℕ, let n := 4 * (N + 3) + 8
        (∫ z, ‖z‖ ^ n * ‖m₀ z‖ ∂Σ) ≤ D₁ N * H ^ (-((n : ℝ) + 4) / 2) := by
  let q (j : ℕ) : ℝ :=
    fourierL1Constant * (2 ^ (j + 2) * (1 + 3 ^ (j + 2))) * Real.sqrt (volume.real K)
  have hq (j : ℕ) : 0 ≤ q j := by
    have := fourierL1Constant_nonneg
    dsimp only [q]
    positivity
  let nn (N : ℕ) := 4 * (N + 3) + 8
  refine ⟨q 0 * L + Lc, fun N ↦ q (nn N) * max L (J (nn N + 2)) + Lc,
    by have := hq 0; positivity,
    fun N ↦ by have := hq (nn N); have := hJ (nn N + 2); positivity, ?_⟩
  intro H hH hH₁ m c hs hc hm0 hm2 hmn m₀
  have he : (⇑(𝓕 m : Sc)) = 𝓕 (m : Space → ℂ) := SchwartzMap.fourier_coe _
  have hsm : ContDiff ℝ ∞ (m : Space → ℂ) := m.smooth ⊤
  constructor
  · obtain ⟨hi, hb⟩ :=
      integrable_japaneseBracket_pow_norm_fourier_of_tsupport_subset 0 hsm hK hs hL hm0 hm2
    rw [← he] at hi hb
    have ha := level_gap_potential_atom_moment_le m c 0 hi
    simp only [pow_zero, one_mul] at ha hb
    exact ha.trans (add_le_add hb hc)
  · intro N n
    let U := max L (J (n + 2))
    let R := H ^ (-((n : ℝ) + 4) / 2)
    let R₂ := H ^ (-((n + 2 : ℕ) : ℝ) / 2)
    have hU : 0 ≤ U := hL.trans (le_max_left _ _)
    have hR₂ : 1 ≤ R₂ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hH hH₁
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) two_pos.le)
    have hR₂R : R₂ ≤ R := by
      apply Real.rpow_le_rpow_of_exponent_ge hH hH₁
      push_cast
      linarith only
    have hR : 1 ≤ R := hR₂.trans hR₂R
    obtain ⟨hi, hb⟩ := integrable_japaneseBracket_pow_norm_fourier_of_tsupport_subset n hsm hK hs
      (mul_nonneg hU (zero_le_one.trans hR₂))
      (fun x ↦ (hm0 x).trans ((le_max_left _ _).trans (le_mul_of_one_le_right hU hR₂)))
      (fun x ↦ (hmn (n + 2) x).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hR₂)))
    rw [← he] at hi hb
    have ha := level_gap_potential_atom_moment_le m c n hi
    calc
      _ ≤ (∫ z, japaneseBracket z ^ n * ‖(𝓕 m : Sc) z‖) + ‖c‖ := ha
      _ ≤ q n * (U * R) + Lc * R := by
        refine add_le_add (hb.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hR₂R hU) (hq n))) ?_
        exact hc.trans (le_mul_of_one_le_right hLc hR)
      _ = (q (nn N) * max L (J (nn N + 2)) + Lc) * R := by
        change q n * (U * R) + Lc * R = (q n * U + Lc) * R
        ring

/-- Every spatial slice of the globally extended potential is supported in
the fixed compact support of the common source cutoff, independently of the
graph, the profile, the scale and the time. -/
theorem tsupport_graphGlobalPotential_slice_subset {t₀ η r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (p : ℕ) (ψ V : ST → ℝ) (Hs P : ℝ → ℝ) (a : ℝ) :
    tsupport (fun x ↦ graphGlobalPotential t₀ η hr hrR p ψ V Hs P (a, x)) ⊆
      tsupport (graphSourceCutoff hr hrR) := by
  have h := tsupport_graph_adjoint_extend_sub_const t₀ (graphSourceCutoff hr hrR) 0
    (graphTrialPotential p ψ V Hs P) (graphCoefficientTime t₀ η a)
  simp only [sub_zero] at h
  exact h

/-- Compare (9.3), for Lemma 9.4 (scalar level gap), potential budgets for the realized graph. For
every Schwartz representative `m` of a spatial slice of `graphGlobalPotential` (for the realized
trial: `W h` at time `a`) and every exterior constant `c` with `‖c‖ ≤ Lc`, the normalized potential
moments of the lower-source row hold with `L₁`, `D₁` fixed before the graph data, `h`, the time and
the scale, *provided* the slice has uniform value and second-jet bounds `L` and scaled jets `J n * H
^ (-n / 2)`. The compact support is supplied by `tsupport_graphGlobalPotential_slice_subset`. -/
theorem exists_uniform_graph_global_potential_moment_budgets
    {t₀ η r R : ℝ} (hr : 0 < r) (hrR : r < R) (p : ℕ) {L Lc : ℝ} (hL : 0 ≤ L) (hLc : 0 ≤ Lc)
    {J : ℕ → ℝ} (hJ : ∀ n, 0 ≤ J n) :
    ∃ L₁ : ℝ, ∃ D₁ : ℕ → ℝ, 0 ≤ L₁ ∧ (∀ N, 0 ≤ D₁ N) ∧
      ∀ (ψ V : ST → ℝ) (Hs P : ℝ → ℝ) (a : ℝ) {H : ℝ}, 0 < H → H ≤ 1 →
      let w := fun x ↦ graphGlobalPotential t₀ η hr hrR p ψ V Hs P (a, x)
      ContDiff ℝ ∞ w → (∀ x, ‖w x‖ ≤ L) → (∀ x, ‖iteratedFDeriv ℝ 2 w x‖ ≤ L) →
      (∀ n x, ‖iteratedFDeriv ℝ n w x‖ ≤ J n * H ^ (-(n : ℝ) / 2)) →
      ∀ (m : Sc) (c : ℂ), (∀ y, m y = (w y : ℂ)) → ‖c‖ ≤ Lc →
      let m₀ (z : Space) := if z = 0 then c else (𝓕 m : Sc) z
      (∫ z, ‖m₀ z‖ ∂Σ) ≤ L₁ ∧
      ∀ N : ℕ, let n := 4 * (N + 3) + 8
        (∫ z, ‖z‖ ^ n * ‖m₀ z‖ ∂Σ) ≤ D₁ N * H ^ (-((n : ℝ) + 4) / 2) := by
  obtain ⟨L₁, D₁, hL₁, hD₁, hmom⟩ := exists_uniform_level_gap_potential_moment_constants
    (graph_source_cutoff_spec hr hrR).2.1.isCompact hL hLc hJ
  refine ⟨L₁, D₁, hL₁, hD₁, ?_⟩
  intro ψ V Hs P a H hH hH₁ w hw hw0 hw2 hwn m c hm hc
  have heq (n : ℕ) (x : Space) := norm_iteratedFDeriv_ofReal_slice_eq hw hm n x
  have hfun : (m : Space → ℂ) = Complex.ofReal ∘ w := funext fun y ↦ hm y
  have hs : tsupport (m : Space → ℂ) ⊆ tsupport (graphSourceCutoff hr hrR) := by
    rw [hfun]
    exact (tsupport_comp_subset Complex.ofReal_zero w).trans
      (tsupport_graphGlobalPotential_slice_subset hr hrR p ψ V Hs P a)
  refine hmom hH hH₁ m c hs hc (fun x ↦ ?_) (fun x ↦ ?_) (fun n x ↦ ?_)
  · rw [hm, Complex.norm_real]
    exact hw0 x
  · rw [heq]
    exact hw2 x
  · rw [heq]
    exact hwn n x

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

/-- The realized extended drift coordinates are jointly smooth for every
`h ∈ (0, hTrial)`. -/
theorem contDiff_graph_join_realized_drift
    {p : ℕ} (rate : ℝ × ℝ) (eG : G ≃L[ℝ] (ℝ × ℝ) × Space) (eW : Y ≃L[ℝ] ((ℝ × ℝ) × ℝ) × Space)
    (base : (ℝ × ℝ) × Space → ℝ) {L₁ L₂ δ a₀ r R ε w M t₀ hTrial bTrial μ η : ℝ}
    {P v : ℝ → ℝ} {corr : ℕ → (ℝ × ℝ) × Space → ℝ} {wave : ℕ → ((ℝ × ℝ) × ℝ) × Space → ℝ}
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
    let B := fun h i q ↦ graphGlobalDrift t₀ η hrCoeff hrCoeffR (ψ h) q i
    ∀ h ∈ Ioo (0 : ℝ) hTrial, ∀ j, ContDiff ℝ ∞ (B h j) := by
  intro L Bext Fext ψ Rcoeff hrCoeff hrCoeffR B h hh j
  rcases hData with ⟨_, _, hP₀, hv₀, hP, hv, _, _, hleast, _, _, _, _, _, _, _, _,
    _, _, _, _, hG103, hG103bd, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrealize⟩
  obtain ⟨_, _, D, hD, hbound⟩ := exists_graph_trial_uniform_metric_bounds rate L hη hrCoeff
    hrCoeffR (half_pos hw) (half_pos hε) (fun h hh ↦ (hrealize h hh).2.1) hG103 hG103bd
  obtain ⟨_, _, graph, hrad, hgap, hmin, _, _, _, _, hψ, _⟩ := hrealize h hh
  obtain ⟨hBs, -⟩ := hbound h hh graph hrad hmin.ge hgap.ge hψ
  change graph.ψ = ψ h at hψ
  rw [hψ] at hBs
  exact (EuclideanSpace.proj j : Space →L[ℝ] ℝ).contDiff.comp hBs

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "GapL²" => WithLp 2 (L² × L²)

/-- Proof of Lemma 9.4 (scalar level gap): the lower-source row cost of
`exists_uniform_level_gap_lower_source_slice_cost` for the realized drift `B h`, with the drift
budgets of `exists_graph_join_realized_drift_moment_budgets` and the potential budgets of
`exists_uniform_level_gap_potential_moment_constants` fixed before `h`, the schedule and the time.
The remaining hypotheses are the Weyl identification `hQ`, its symmetry, the kernel envelope
moments, the band condition, and the compact support and (scaled) jets of the potential slice. -/
theorem exists_graph_join_realized_lower_source_slice_cost
    {p : ℕ} (rate : ℝ × ℝ) (eG : G ≃L[ℝ] (ℝ × ℝ) × Space) (eW : Y ≃L[ℝ] ((ℝ × ℝ) × ℝ) × Space)
    (base : (ℝ × ℝ) × Space → ℝ) {L₁ L₂ δ a₀ r R ε w M t₀ hTrial bTrial μ η : ℝ}
    {P v : ℝ → ℝ} {corr : ℕ → (ℝ × ℝ) × Space → ℝ} {wave : ℕ → ((ℝ × ℝ) × ℝ) × Space → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P v corr wave
      t₀ hTrial bTrial μ)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hr : 1 < r) (hw : 0 < w) (hε : 0 < ε)
    {K : ℕ → ℝ} {C β L₀ Lm Lc : ℝ} (hC : 10 ≤ C) (hK : ∀ i, 0 < K i) (hL₀ : 0 ≤ L₀)
    {Kp : Set Space} (hKp : IsCompact Kp) (hLm : 0 ≤ Lm) (hLc : 0 ≤ Lc)
    {Jp D₀ : ℕ → ℝ} (hJp : ∀ n, 0 ≤ Jp n) (hD₀ : ∀ n, 0 ≤ D₀ n) :
    let L := graphTrialBallGraphChart eG
    let Bext := trialBallCoefficientExtension eG 2060 R base
    let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
    let ψ (h : ℝ) (q : ST) := graphTrialIndependentSmoothedGraph L Bext Fext
      ((q.1 • rate, acousticScale h δ q.1), q)
    let Rcoeff := r - (r - 1) / 8
    let hrCoeff : 0 < Rcoeff := by dsimp only [Rcoeff]; linarith only [hr]
    let hrCoeffR : Rcoeff < r := by dsimp only [Rcoeff]; linarith only [hr]
    let B := fun h i q ↦ graphGlobalDrift t₀ η hrCoeff hrCoeffR (ψ h) q i
    ∃ D : ℕ → ℕ → ℝ, (∀ i N, 0 ≤ D i N) ∧
      ∀ h ∈ Ioo (0 : ℝ) hTrial, ∀ {A widths : ℕ → ℝ}, (∀ j, 0 < widths j) → (∀ j, 0 ≤ A j) →
      ∀ (hsched : Tendsto (fun j ↦ A j - Real.sqrt (A j)) atTop atTop)
      {pw a : ℝ}, 1 ≤ pw → 100 * C < K 0 →
      (∀ j, 10 ^ 5 * pw * C ^ 4 * K j < K (j + 1)) →
      h ≤ 1 → 0 ≤ a → 1 ≤ Real.log (sourceScheduleScale h δ a)⁻¹ →
      ∀ (γ : ℝ) (i : ℕ) {vv : ScalarCoordinates 3 → ℂ}, ContDiff ℝ ∞ vv →
      ∀ (b : Fin 3 → Sc) (s st U m : Sc) (c : ℂ),
      (∀ j y, b j y = (B h j (a, y) : ℂ)) →
      (∀ y, s y = vv (scalarSliceMap a y)) →
      (∀ y, st y = scalarTimeDeriv vv (scalarSliceMap a y)) →
      tsupport (m : Space → ℂ) ⊆ Kp → ‖c‖ ≤ Lc →
      (∀ x, ‖m x‖ ≤ Lm) → (∀ x, ‖iteratedFDeriv ℝ 2 (m : Space → ℂ) x‖ ≤ Lm) →
      (∀ n x, ‖iteratedFDeriv ℝ n (m : Space → ℂ) x‖ ≤
        Jp n * sourceScheduleScale h δ a ^ (-(n : ℝ) / 2)) →
      ∀ (q : Fin 2 → Fin 2 → Space → Space → ℂ) (E : Fin 2 → Fin 2 → Space → ℝ)
        (Q : Fin 2 → Fin 2 → L² →L[ℂ] L²),
      (∀ k j, Measurable (Function.uncurry (q k j))) → (∀ k j, Measurable (E k j)) →
      (∀ k j z y, ‖q k j z y‖ ≤ E k j z) → (∀ k j, Integrable (E k j) Σ) →
      (∀ k j u, ⇑(Q k j u) =ᵐ[volume] weylFourierOp Σ (q k j) u) →
      (∀ x y : GapL², inner ℝ x (levelGapWeylBlock Q y) = inner ℝ (levelGapWeylBlock Q x) y) →
      let H := sourceScheduleScale h δ a
      let levels := sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hsched a
      let N := levels.card
      let n := 4 * (N + 3) + 8
      let R := H ^ (-((n : ℝ) + 4) / 2)
      (∀ k j z y, q k j z y ≠ 0 → y ∈ annularBand H (K i) (C / 2)) →
      (∀ k j, (∫ z, E k j z ∂Σ) ≤ L₀) →
      (∀ k j, Integrable (fun z ↦ ‖z‖ ^ n * E k j z) Σ) →
      (∀ k j, (∫ z, ‖z‖ ^ n * E k j z ∂Σ) ≤ D₀ N * R) →
      let Δ := fun j ↦ smoothStageIncrement A widths δ j a
      let F := smoothLevel γ (δ / 32) A widths i a
      let X := annularTailX levels K Δ (γ * a) C H (Lp.fourierTransformₗᵢ Space ℂ (s.toLp 2 volume))
        (Lp.fourierTransformₗᵢ Space ℂ (st.toLp 2 volume))
      let Y := annularTailY levels K Δ (γ * a) C H (Lp.fourierTransformₗᵢ Space ℂ (U.toLp 2 volume))
      let Z₁ := ((H⁻¹ : ℝ) : ℂ) • s
      let Z₂ := st + adjointSpatialDriftSlice b s
      let z : GapL² := WithLp.toLp 2 (Z₁.toLp 2 volume, Z₂.toLp 2 volume)
      let f := levelGapLowerSourceSchwartz δ β c m Z₁ Z₂ s U
      let u : GapL² := WithLp.toLp 2 (f.1.toLp 2 volume, f.2.toLp 2 volume)
      let r := levelRamp (A i) (Real.sqrt (A i)) a
      |(r ^ 2 * Real.exp (-2 * F) * H ^ (1 / 2 : ℝ)) *
        (inner ℝ u (levelGapWeylBlock Q z) + inner ℝ z (levelGapWeylBlock Q u))| ≤
        D i N * (H ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)) := by
  intro L Bext Fext ψ Rcoeff hrCoeff hrCoeffR B
  have hBs := contDiff_graph_join_realized_drift rate eG eW base hData hη hr hw hε
  obtain ⟨M₀, Dm, hM₀, hDm, hdrift⟩ :=
    exists_graph_join_realized_drift_moment_budgets rate eG eW base hData hδ hη hr hw hε
  obtain ⟨Lpot, Dpot, hLpot, hDpot, hpot⟩ :=
    exists_uniform_level_gap_potential_moment_constants hKp hLm hLc hJp
  obtain ⟨D, hD, hcost⟩ := exists_uniform_level_gap_lower_source_slice_cost (β := β)
    hC hK hδ hM₀ hL₀ hLpot hDm hD₀ hDpot
  refine ⟨D, hD, ?_⟩
  intro h hh A widths ht hA hs pw a hp hk hg hh₁ ha hlog γ i vv hv b s st U m c hb hs₁ hst
    hms hc hm0 hm2 hmn q E Q hqm hEm hqa hEi hQ hsym H levels N n R hband hEL hEn hED
  have hHp : 0 < H := mul_pos hh.1 (Real.exp_pos _)
  have hH₁ : H ≤ 1 := (mul_le_of_le_one_right hh.1.le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) ha))).trans hh₁
  obtain ⟨hM, hJm⟩ := hdrift h hh a ha hH₁ b hb
  obtain ⟨hmL, hmD⟩ := hpot hHp hH₁ m c hms hc hm0 hm2 hmn
  exact hcost ht hA hs hp hk hg hh.1 hh₁ ha hlog γ i (hBs h hh) hv b s st U m c hb hs₁ hst hM
    q E Q hqm hEm hqa hEi hQ hsym (hJm (2 * (N + 7))) hband hEL hmL hEn hED (hmD N)

/-- Proof of Lemma 9.4 (scalar level gap): the projected and separated Hill row budgets `Loc`, `Far`
of `exists_uniform_level_gap_hill_row_mass_cost` for the realized drift `B h`, fixed before `h`, the
schedule and the time. The drift moment hypotheses are discharged by
`exists_graph_join_realized_drift_moment_budgets`. These are the row-mass inputs `Loc`, `Far` of the
transport-commutator, differentiated-weight, slow and ordered Hill costs. -/
theorem exists_graph_join_realized_hill_row_mass_cost
    {p : ℕ} (rate : ℝ × ℝ) (eG : G ≃L[ℝ] (ℝ × ℝ) × Space) (eW : Y ≃L[ℝ] ((ℝ × ℝ) × ℝ) × Space)
    (base : (ℝ × ℝ) × Space → ℝ) {L₁ L₂ δ a₀ r R ε w M t₀ hTrial bTrial μ η : ℝ}
    {P v : ℝ → ℝ} {corr : ℕ → (ℝ × ℝ) × Space → ℝ} {wave : ℕ → ((ℝ × ℝ) × ℝ) × Space → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P v corr wave
      t₀ hTrial bTrial μ)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hr : 1 < r) (hw : 0 < w) (hε : 0 < ε)
    {K : ℕ → ℝ} {C : ℝ} (hC : 1 ≤ C) (hK : ∀ i, 2 < K i / C)
    (hsep : ∀ j k, j < k → 2 * C ^ 2 * K j < K k) :
    let L := graphTrialBallGraphChart eG
    let Bext := trialBallCoefficientExtension eG 2060 R base
    let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
    let ψ (h : ℝ) (q : ST) := graphTrialIndependentSmoothedGraph L Bext Fext
      ((q.1 • rate, acousticScale h δ q.1), q)
    let Rcoeff := r - (r - 1) / 8
    let hrCoeff : 0 < Rcoeff := by dsimp only [Rcoeff]; linarith only [hr]
    let hrCoeffR : Rcoeff < r := by dsimp only [Rcoeff]; linarith only [hr]
    let B := fun h i q ↦ graphGlobalDrift t₀ η hrCoeff hrCoeffR (ψ h) q i
    ∃ (M₀ : ℝ) (Loc : ℕ → ℕ → ℝ) (Far : ℝ), 0 ≤ M₀ ∧ (∀ i n, 0 ≤ Loc i n) ∧ 0 ≤ Far ∧
      ∀ h ∈ Ioo (0 : ℝ) hTrial, ∀ {A widths : ℕ → ℝ}, (∀ j, 0 < widths j) → (∀ j, 0 ≤ A j) →
      ∀ (hsched : Tendsto (fun j ↦ A j - Real.sqrt (A j)) atTop atTop) {a : ℝ},
      h ≤ 1 → 0 ≤ a → 1 ≤ Real.log (sourceScheduleScale h δ a)⁻¹ →
      ∀ (γ : ℝ) (i : ℕ) {vv : ScalarCoordinates 3 → ℂ}, ContDiff ℝ ∞ vv →
      ∀ (b : Fin 3 → Sc) (s st U : Sc),
      (∀ j y, b j y = (B h j (a, y) : ℂ)) →
      (∀ y, s y = vv (scalarSliceMap a y)) →
      (∀ y, st y = scalarTimeDeriv vv (scalarSliceMap a y)) →
      let H := sourceScheduleScale h δ a
      let levels := sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hsched a
      let n := levels.card
      let Δ := fun j ↦ smoothStageIncrement A widths δ j a
      let F := smoothLevel γ (δ / 32) A widths i a
      let G := enlargedThresholdProjection (C / 2) H (K i)
      let z₁ := (((H⁻¹ : ℝ) : ℂ) • s : Sc).toLp 2 volume
      let z₂ := (st + adjointSpatialDriftSlice b s).toLp 2 volume
      let X := annularTailX levels K Δ (γ * a) C H
        (Lp.fourierTransformₗᵢ Space ℂ (s.toLp 2 volume))
        (Lp.fourierTransformₗᵢ Space ℂ (st.toLp 2 volume))
      let Y := annularTailY levels K Δ (γ * a) C H
        (Lp.fourierTransformₗᵢ Space ℂ (U.toLp 2 volume))
      let ρ := H ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)
      Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) * (‖G z₁‖ + ‖G z₂‖) ^ 2 ≤ Loc i n * ρ ∧
      Real.exp (-F) ^ 2 * (H ^ (2 * n + 20)) ^ 2 * (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) ≤ Far * ρ ∧
      Real.exp (-F) ^ 2 * H ^ (1 / 2 : ℝ) * H ^ (2 * (n + 1 + 3)) *
        (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) ≤ 8 * (1 + M₀) ^ 2 * ρ := by
  intro L Bext Fext ψ Rcoeff hrCoeff hrCoeffR B
  have hBs := contDiff_graph_join_realized_drift rate eG eW base hData hη hr hw hε
  obtain ⟨M₀, Dm, hM₀, hDm, hdrift⟩ :=
    exists_graph_join_realized_drift_moment_budgets rate eG eW base hData hδ hη hr hw hε
  obtain ⟨Loc, Far, hLoc, hFar, hcost⟩ :=
    exists_uniform_level_gap_hill_row_mass_cost hC hK hsep hδ hM₀ hDm
  refine ⟨M₀, Loc, Far, hM₀, hLoc, hFar, ?_⟩
  intro h hh A widths ht hA hs a hh₁ ha hlog γ i vv hv b s st U hb hs₁ hst H levels n
  have hH₁ : H ≤ 1 := (mul_le_of_le_one_right hh.1.le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) ha))).trans hh₁
  obtain ⟨hM, hJm⟩ := hdrift h hh a ha hH₁ b hb
  exact hcost ht hA hs hh.1 hh₁ ha hlog γ i (hBs h hh) hv b s st U hb hs₁ hst hM (hJm (2 * n + 13))

end NLW

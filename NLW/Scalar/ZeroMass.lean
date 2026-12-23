module

public import NLW.Scalar.ScalarMeasure

/-! # Vanishing scalar defect mass

The constant test turns exclusion of extracted measures into convergence of the
full sequence. Closed localizations can overlap, and a vanishing field error
can be included in the elliptic estimate for the gradient.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace NLW

/-- The mass of two closed localizations counts their common part twice. -/
theorem measureReal_univ_add_inter_of_closed_cover
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {s t : Set X}
    (hs : IsClosed s) (ht : IsClosed t) (hcover : μ (s ∪ t)ᶜ = 0) :
    μ.real univ + μ.real (s ∩ t) = μ.real s + μ.real t := by
  have hcompl : μ.real (s ∪ t)ᶜ = 0 := (measureReal_eq_zero_iff (measure_ne_top μ _)).mpr hcover
  have hmass : μ.real (s ∪ t) = μ.real univ := by
    simpa only [hcompl, add_zero] using
      (measureReal_add_measureReal_compl (μ := μ) (hs.union ht).measurableSet)
  rw [← hmass, measureReal_union_add_inter ht.measurableSet]

/-- A measure concentrated on a countable family of null localizations is zero. -/
theorem measure_eq_zero_of_null_cover
    {X ι : Type*} [MeasurableSpace X] [Countable ι]
    {μ : Measure X} (s : ι → Set X) (hcover : μ (⋃ i, s i)ᶜ = 0)
    (hnull : ∀ i, μ (s i) = 0) : μ = 0 := by
  apply Measure.measure_univ_eq_zero.mp
  rw [← union_compl_self (⋃ i, s i)]
  exact measure_union_null (measure_iUnion_null hnull) hcover

/-- If every subsequence has a further subsequence with a zero limit measure,
its identity test tends to zero on the full sequence. A vanishing discrepancy
between that test and the squared norm is allowed. -/
theorem tendsto_norm_sq_zero_of_zero_measure_subseq
    {X H : Type*} [MeasurableSpace X] [SeminormedAddCommGroup H]
    {u : ℕ → H} {q : ℕ → ℝ}
    (hunit : Tendsto (fun n ↦ q n - ‖u n‖ ^ 2) atTop (𝓝 0))
    (hextract : ∀ σ : ℕ → ℕ, StrictMono σ →
      ∃ (τ : ℕ → ℕ) (μ : Measure X), StrictMono τ ∧ μ = 0 ∧
        Tendsto (fun n ↦ q (σ (τ n))) atTop (𝓝 (μ.real univ))) :
    Tendsto (fun n ↦ ‖u n‖ ^ 2) atTop (𝓝 0) := by
  have hq : Tendsto q atTop (𝓝 0) := by
    by_contra h
    obtain ⟨s, hs, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.mp h
    obtain ⟨σ, hσ, hout⟩ := extraction_of_frequently_atTop hfreq
    obtain ⟨τ, μ, _, hμ, hlim⟩ := hextract σ hσ
    rw [hμ, measureReal_zero_apply] at hlim
    obtain ⟨n, hn⟩ := (hlim.eventually_mem hs).exists
    exact hout (τ n) hn
  simpa only [sub_sub_cancel, sub_zero] using hq.sub hunit

/-- Apply scalar Riesz extraction to every subsequence and use exclusion of
its finite regular representing measures to recover the full squared-norm limit. -/
theorem tendsto_norm_sq_zero_of_scalar_measure_exclusion
    {X V H : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace.SeparableSpace V]
    [SeminormedAddCommGroup H]
    (i : V →L[ℝ] C(X, ℝ)) (hi : DenseRange i) (unit : V) (hunit : i unit = 1)
    (L : ℕ → V →ₗ[ℝ] ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ n v, ‖L n v‖ ≤ M * ‖v‖)
    (hpos : ∀ v, (∀ x, 0 ≤ i v x) → ∀ ε > 0, ∀ᶠ n in atTop, -ε ≤ L n v)
    {u : ℕ → H}
    (hidentity : Tendsto (fun n ↦ L n unit - ‖u n‖ ^ 2) atTop (𝓝 0))
    (hexclude : ∀ (σ : ℕ → ℕ) (μ : Measure X), StrictMono σ →
      IsFiniteMeasure μ → μ.Regular →
      (∀ v, Tendsto (fun n ↦ L (σ n) v) atTop (𝓝 (∫ x, i v x ∂μ))) → μ = 0) :
    Tendsto (fun n ↦ ‖u n‖ ^ 2) atTop (𝓝 0) := by
  apply tendsto_norm_sq_zero_of_zero_measure_subseq (X := X) hidentity
  intro σ hσ
  obtain ⟨τ, μ, hτ, hfinite, hregular, htests, hmass⟩ :=
    exists_subseq_scalar_riesz_measure i hi unit hunit (fun n ↦ L (σ n)) hM
      (fun n v ↦ hbound (σ n) v)
      (fun v hv ε hε ↦ hσ.tendsto_atTop.eventually (hpos v hv ε hε))
  exact ⟨τ, μ, hτ, hexclude (σ ∘ τ) μ (hσ.comp hτ) hfinite hregular htests, hmass⟩

/-- A uniform elliptic squared-norm bound with a vanishing field term gives
vanishing gradient norm once the defect squared norms tend to zero. -/
theorem tendsto_gradient_norm_zero_of_norm_sq_bound
    {ι E F G : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    [SeminormedAddCommGroup G] {l : Filter ι} {u : ι → E} {w : ι → F} {grad : ι → G}
    {C D : ℝ} (hbound : ∀ᶠ n in l, ‖grad n‖ ^ 2 ≤ C * ‖u n‖ ^ 2 + D * ‖w n‖ ^ 2)
    (hu : Tendsto (fun n ↦ ‖u n‖ ^ 2) l (𝓝 0))
    (hw : Tendsto (fun n ↦ ‖w n‖) l (𝓝 0)) :
    Tendsto (fun n ↦ ‖grad n‖) l (𝓝 0) := by
  have hupper : Tendsto (fun n ↦ C * ‖u n‖ ^ 2 + D * ‖w n‖ ^ 2) l (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] using
      ((tendsto_const_nhds (x := C)).mul hu).add
        ((tendsto_const_nhds (x := D)).mul (hw.pow 2))
  have hsq : Tendsto (fun n ↦ ‖grad n‖ ^ 2) l (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun n ↦ sq_nonneg ‖grad n‖) hbound hupper
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [hsq.eventually_lt_const (pow_pos hε 2)] with n hn
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hn

end NLW

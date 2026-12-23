module

public import NLW.Scalar.PathChoice
public import NLW.Scalar.SelectedLimit
public import NLW.Scalar.SupportControl

/-! # Complete limits of state-action trajectories

A common sequence of selected state-action paths gives a complete limiting differential
inclusion. Weighted marginals and an initial deficit budget provide the selected paths.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {K : Set E} {F : E → Set (E × ℝ)}

/-- The same locally uniform subsequence preserves the state constraint, the joint
velocity-action inclusion, and the two signed upper action rates. The complementary
cutoff controls both occupation outside the state set and the projection errors. -/
theorem exists_selected_path_limit_with_inclusion
    (hK : IsCompact K) (hKne : K.Nonempty)
    (hgraph : IsCompact {p : E × (E × ℝ) | p.1 ∈ K ∧ p.2 ∈ F p.1})
    (hconvex : ∀ x ∈ K, Convex ℝ (F x))
    {Xj : ℕ → ℝ → E} {Ij : ℕ → ℝ → ℝ} {L : ℝ≥0} {B : ℝ}
    (hlip : ∀ j, LipschitzWith L (fun t ↦ (Xj j t, Ij j t)))
    (hXzero : ∀ j, ‖Xj j 0‖ ≤ B) (hIzero : ∀ j, Ij j 0 = 0)
    (hInt : ∀ (j : ℕ) (n : ℤ), Ij j n ≤ Real.log (16 * (1 + (n.natAbs : ℝ)) ^ 2))
    {ε radius T δ : ℕ → ℝ} {θ : ℕ → E → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (hradius : Tendsto radius atTop (𝓝 0))
    (hT : Tendsto T atTop atTop) (hδ : Tendsto δ atTop (𝓝 0))
    (hout : ∀ j t, ε j ≤ Metric.infDist (Xj j t) K → θ j (Xj j t) = 0)
    (hnonneg : ∀ j t, 0 ≤ 1 - θ j (Xj j t))
    (hint : ∀ j a b, IntervalIntegrable (fun t ↦ 1 - θ j (Xj j t)) volume a b)
    (hpenalty : ∀ j, (∫ t in Icc (-T j) (T j), (1 - θ j (Xj j t))) ≤ δ j)
    (hmoll : ∀ j s (ℓ : (E × ℝ) →L[ℝ] ℝ) (b : ℝ),
      (∀ y ∈ K, dist y (Xj j s) ≤ radius j → ∀ w ∈ F y, ℓ w ≤ b) →
      ℓ (deriv (fun t ↦ (Xj j t, Ij j t)) s) ≤ b + |b| * (1 - θ j (Xj j s))) :
    ∃ (σ : ℕ → ℕ) (X : ℝ → E) (I : ℝ → ℝ),
      StrictMono σ ∧ LipschitzWith L (fun t ↦ (X t, I t)) ∧
      TendstoLocallyUniformly (fun j t ↦ (Xj (σ j) t, Ij (σ j) t))
        (fun t ↦ (X t, I t)) atTop ∧
      MapsTo X univ K ∧ I 0 = 0 ∧
      (∀ n : ℤ, I n ≤ Real.log (16 * (1 + |(n : ℝ)|) ^ 2)) ∧
      (∀ᵐ t ∂volume, ∃ v ∈ F (X t), HasDerivAt (fun s ↦ (X s, I s)) v t) ∧
      limsup (fun t ↦ I t / t) atTop ≤ 0 ∧ limsup (fun t ↦ I (-t) / t) atTop ≤ 0 := by
  have hwindow (j : ℕ) :
      IntegrableOn (fun t ↦ 1 - θ j (Xj j t)) (Icc (-T j) (T j)) :=
    ((intervalIntegrable_iff' (by simp)).mp (hint j (-T j) (T j))).mono_set Icc_subset_uIcc
  obtain ⟨σ, X, I, hσ, hLip, hlim, hmem, hI0, hbound, hforward, hbackward⟩ :=
    exists_selected_path_limit hK hKne hlip hXzero hIzero hInt hε hT hδ
      hout hnonneg hwindow hpenalty
  have hstate (t : ℝ) : X t ∈ K := hmem (mem_univ t)
  have hAC (a b : ℝ) : AbsolutelyContinuousOnInterval (fun t ↦ (X t, I t)) a b :=
    hLip.lipschitzOnWith.absolutelyContinuousOnInterval
  have hxlim : TendstoLocallyUniformly (fun j t ↦ Xj (σ j) t) X atTop :=
    uniformContinuous_fst.comp_tendstoLocallyUniformly hlim
  have hvanish (a b : ℝ) (hab : a < b) :
      Tendsto (fun j ↦ ∫ t in a..b, (1 - θ (σ j) (Xj (σ j) t))) atTop (𝓝 0) :=
    (tendsto_intervalIntegral_of_le_expanding_window hT hδ hnonneg hwindow hpenalty
      hab.le).comp hσ.tendsto_atTop
  have hinclusion :=
    ae_deriv_mem_velocity_fiber_of_mollifier_bounds hgraph
      (fun j a b ↦ (hlip (σ j)).lipschitzOnWith.absolutelyContinuousOnInterval)
      hAC hlim hxlim (hradius.comp hσ.tendsto_atTop)
      (fun j ↦ hnonneg (σ j)) (fun j ↦ hint (σ j)) hvanish (fun j ↦ hmoll (σ j))
      (continuous_fst.comp hLip.continuous) hstate (fun t ↦ hconvex _ (hstate t))
  refine ⟨σ, X, I, hσ, hLip, hlim, hmem, hI0, hbound, ?_, hforward, hbackward⟩
  filter_upwards [hinclusion, ae_differentiableAt_of_absolutelyContinuousOnIntervals hAC] with
    t ht hdiff
  exact ⟨_, ht, hdiff.hasDerivAt⟩

/-- Weighted probability marginals and the quantitative initial deficit budget select
starting points whose complete state-action paths converge along a common subsequence.
The limit stays in the prescribed support and has a joint velocity-action derivative
in its convex fiber almost everywhere. Both signed upper linear action rates are
nonpositive. -/
theorem exists_trajectory_limit_of_weighted_marginals
    [MeasurableSpace E] (hK : IsCompact K) (hKne : K.Nonempty)
    (hgraph : IsCompact {p : E × (E × ℝ) | p.1 ∈ K ∧ p.2 ∈ F p.1})
    (hconvex : ∀ x ∈ K, Convex ℝ (F x))
    {μ : ℕ → Measure E} [∀ j, IsProbabilityMeasure (μ j)]
    {Xj : ℕ → ℝ → E → E} {Ij : ℕ → ℝ → E → ℝ} {Vj : ℕ → E → E × ℝ}
    {L : ℝ≥0} {B : ℝ}
    (hstarts : ∀ j, ∀ᵐ x ∂μ j, ‖x‖ ≤ B)
    (hXzero : ∀ j x, Xj j 0 x = x) (hIzero : ∀ j x, Ij j 0 x = 0)
    (hXmeas : ∀ j, Measurable (fun z : E × ℝ ↦ Xj j z.2 z.1))
    (hImeas : ∀ j t, Measurable (Ij j t))
    (hlip : ∀ j x, LipschitzWith L (fun t ↦ (Xj j t x, Ij j t x)))
    (hflow : ∀ j t x,
      HasDerivAt (fun s ↦ (Xj j s x, Ij j s x)) (Vj j (Xj j t x)) t)
    {ε radius T : ℕ → ℝ} {θ : ℕ → E → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (hradius : Tendsto radius atTop (𝓝 0))
    (hT : Tendsto T atTop atTop) (hTnonneg : ∀ j, 0 ≤ T j)
    (hθmeas : ∀ j, Measurable (θ j)) (hθ : ∀ j x, θ j x ∈ Icc (0 : ℝ) 1)
    (hout : ∀ j x, ε j ≤ Metric.infDist x K → θ j x = 0)
    (hmoll : ∀ j x (ℓ : (E × ℝ) →L[ℝ] ℝ) (b : ℝ),
      (∀ y ∈ K, dist y x ≤ radius j → ∀ w ∈ F y, ℓ w ≤ b) →
      ℓ (Vj j x) ≤ b + |b| * (1 - θ j x))
    (hmarg : ∀ j t, MeasurePreserving (Xj j t)
      ((μ j).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (Ij j t x)))) (μ j))
    (hbudget : ∀ j, (∫⁻ x, ENNReal.ofReal (1 - θ j x) ∂μ j) ≤
      ENNReal.ofReal (pathPenaltyBudget (L : ℝ) (T j))) :
    ∃ (x : ℕ → E) (σ : ℕ → ℕ) (X : ℝ → E) (I : ℝ → ℝ),
      (∀ j, ‖x j‖ ≤ B) ∧ StrictMono σ ∧ LipschitzWith L (fun t ↦ (X t, I t)) ∧
      TendstoLocallyUniformly (fun j t ↦ (Xj (σ j) t (x (σ j)), Ij (σ j) t (x (σ j))))
        (fun t ↦ (X t, I t)) atTop ∧
      MapsTo X univ K ∧ I 0 = 0 ∧
      (∀ n : ℤ, I n ≤ Real.log (16 * (1 + |(n : ℝ)|) ^ 2)) ∧
      (∀ᵐ t ∂volume, ∃ v ∈ F (X t), HasDerivAt (fun s ↦ (X s, I s)) v t) ∧
      limsup (fun t ↦ I t / t) atTop ≤ 0 ∧ limsup (fun t ↦ I (-t) / t) atTop ≤ 0 := by
  have haction (j : ℕ) (t : ℝ) (x : E) : |Ij j t x| ≤ (L : ℝ) * |t| := by
    have h : LipschitzWith L (fun s ↦ Ij j s x) := by
      simpa only [one_mul, Function.comp_def] using LipschitzWith.prod_snd.comp (hlip j x)
    simpa only [Real.dist_eq, hIzero j x, sub_zero] using h.dist_le_mul t 0
  have hp (j : ℕ) : Measurable (fun x ↦ 1 - θ j x) :=
    measurable_const.sub (hθmeas j)
  have hp0 (j : ℕ) (x : E) : 0 ≤ 1 - θ j x := sub_nonneg.mpr (hθ j x).2
  have hsample (j : ℕ) :
      ∃ x ∈ {x : E | ‖x‖ ≤ B},
        (∀ n : ℤ, Ij j n x ≤ Real.log (16 * (1 + (n.natAbs : ℝ)) ^ 2)) ∧
        IntegrableOn (fun t ↦ 1 - θ j (Xj j t x)) (Icc (-T j) (T j)) ∧
        (∫ t in Icc (-T j) (T j), (1 - θ j (Xj j t x))) ≤ 1 / (T j + 1) :=
    exists_sample_action_defect_le_of_measurePreserving (hTnonneg j) L.coe_nonneg
      (hstarts j) (hXmeas j) (hp j) (hp0 j) (hImeas j) (haction j) (hmarg j) (hbudget j)
  choose x hx hInt _hwindow hpenalty using hsample
  have hint (j : ℕ) (a b : ℝ) :
      IntervalIntegrable (fun t ↦ 1 - θ j (Xj j t (x j))) volume a b := by
    have hm := ((hp j).comp (hXmeas j)).comp (measurable_prodMk_left (x := x j))
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hm.aestronglyMeasurable ?_
    refine ae_of_all _ fun t ↦ ?_
    change ‖1 - θ j (Xj j t (x j))‖ ≤ ‖(1 : ℝ)‖
    rw [Real.norm_eq_abs, abs_of_nonneg (hp0 j _), norm_one]
    exact sub_le_self _ (hθ j _).1
  obtain ⟨σ, X, I, hσ, hLip, hlim, hmem, hI0, hbound, hinc, hforward, hbackward⟩ :=
    exists_selected_path_limit_with_inclusion hK hKne hgraph hconvex
      (fun j ↦ hlip j (x j)) (fun j ↦ (hXzero j (x j)).symm ▸ hx j)
      (fun j ↦ hIzero j (x j)) hInt hε hradius hT
      (tendsto_pathPenalty_threshold_atTop.comp hT) (fun j t ↦ hout j _)
      (fun j t ↦ hp0 j _) hint hpenalty (by
        intro j t ℓ b hb
        rw [(hflow j t (x j)).deriv]
        exact hmoll j _ ℓ b hb)
  exact ⟨x, σ, X, I, hx, hσ, hLip, hlim, hmem, hI0, hbound, hinc, hforward, hbackward⟩

end NLW

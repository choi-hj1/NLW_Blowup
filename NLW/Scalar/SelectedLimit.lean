module

public import NLW.Scalar.PathCompact
public import NLW.Scalar.PathEnvelope
public import NLW.Scalar.PathTube

/-! # Limits of selected paths

The signed integer bounds and shrinking occupation penalties from path selection
pass to a common locally uniform limit of the state and action.
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped NNReal Topology

/-- A nonnegative penalty whose integral on an expanding centered window is bounded
by a quantity tending to zero has vanishing mass on each fixed bounded interval. -/
theorem tendsto_intervalIntegral_of_le_expanding_window
    {p : ℕ → ℝ → ℝ} {T δ : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (hδ : Tendsto δ atTop (𝓝 0)) (hnonneg : ∀ j t, 0 ≤ p j t)
    (hint : ∀ j, IntegrableOn (p j) (Icc (-T j) (T j)))
    (hpenalty : ∀ j, (∫ t in Icc (-T j) (T j), p j t) ≤ δ j)
    {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun j ↦ ∫ t in a..b, p j t) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hδ
    (Eventually.of_forall fun j ↦ intervalIntegral.integral_nonneg_of_forall hab (hnonneg j))
    ?_
  filter_upwards [hT.eventually (eventually_ge_atTop (max (-a) b))] with j hj
  have ha : -T j ≤ a := neg_le.mp ((le_max_left (-a) b).trans hj)
  have hb : b ≤ T j := (le_max_right (-a) b).trans hj
  have hwindow : -T j ≤ T j := ha.trans (hab.trans hb)
  have hi : IntervalIntegrable (p j) volume (-T j) (T j) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hwindow).mpr (hint j)
  calc
    (∫ t in a..b, p j t) ≤ ∫ t in -T j..T j, p j t :=
      intervalIntegral.integral_mono_interval ha hab hb (ae_of_all _ (hnonneg j)) hi
    _ = ∫ t in Icc (-T j) (T j), p j t := by
      rw [intervalIntegral.integral_of_le hwindow, integral_Icc_eq_integral_Ioc]
    _ ≤ δ j := hpenalty j

/-- Selected state-action paths with a common Lipschitz bound and bounded initial states
have a common locally uniform subsequential limit. Vanishing cutoff penalties keep the
limit state in the compact set, and the signed integer bounds give nonpositive normalized
action limsups at both ends. -/
theorem exists_selected_path_limit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsCompact K) (hKne : K.Nonempty)
    {Xj : ℕ → ℝ → E} {Ij : ℕ → ℝ → ℝ} {L : ℝ≥0} {B : ℝ}
    (hlip : ∀ j, LipschitzWith L (fun t ↦ (Xj j t, Ij j t)))
    (hXzero : ∀ j, ‖Xj j 0‖ ≤ B) (hIzero : ∀ j, Ij j 0 = 0)
    (hInt : ∀ (j : ℕ) (n : ℤ), Ij j n ≤ Real.log (16 * (1 + (n.natAbs : ℝ)) ^ 2))
    {ε T δ : ℕ → ℝ} {θ : ℕ → E → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (hT : Tendsto T atTop atTop) (hδ : Tendsto δ atTop (𝓝 0))
    (hout : ∀ j t, ε j ≤ Metric.infDist (Xj j t) K → θ j (Xj j t) = 0)
    (hnonneg : ∀ j t, 0 ≤ 1 - θ j (Xj j t))
    (hint : ∀ j, IntegrableOn (fun t ↦ 1 - θ j (Xj j t)) (Icc (-T j) (T j)))
    (hpenalty : ∀ j, (∫ t in Icc (-T j) (T j), (1 - θ j (Xj j t))) ≤ δ j) :
    ∃ (σ : ℕ → ℕ) (X : ℝ → E) (I : ℝ → ℝ),
      StrictMono σ ∧ LipschitzWith L (fun t ↦ (X t, I t)) ∧
      TendstoLocallyUniformly (fun j t ↦ (Xj (σ j) t, Ij (σ j) t))
        (fun t ↦ (X t, I t)) atTop ∧
      MapsTo X univ K ∧ I 0 = 0 ∧
      (∀ n : ℤ, I n ≤ Real.log (16 * (1 + |(n : ℝ)|) ^ 2)) ∧
      limsup (fun t ↦ I t / t) atTop ≤ 0 ∧ limsup (fun t ↦ I (-t) / t) atTop ≤ 0 := by
  have hzero (j : ℕ) : ‖(Xj j 0, Ij j 0)‖ ≤ B := by
    rw [Prod.norm_def, hIzero j, norm_zero, max_eq_left (norm_nonneg _)]
    exact hXzero j
  obtain ⟨σ, F, hσ, hF, hconv⟩ :=
    exists_lipschitz_subseq_tendstoLocallyUniformly hlip hzero
  have hX : TendstoLocallyUniformly (fun j t ↦ Xj (σ j) t) (Prod.fst ∘ F) atTop :=
    uniformContinuous_fst.comp_tendstoLocallyUniformly hconv
  have hI : TendstoLocallyUniformly (fun j t ↦ Ij (σ j) t) (Prod.snd ∘ F) atTop :=
    uniformContinuous_snd.comp_tendstoLocallyUniformly hconv
  have hpoint (t : ℝ) : Tendsto (fun j ↦ Ij (σ j) t) atTop (𝓝 (F t).2) :=
    hI.tendstoLocallyUniformlyOn.tendsto_at (mem_univ t)
  have hI0 : (F 0).2 = 0 :=
    tendsto_nhds_unique (hpoint 0)
      (tendsto_const_nhds.congr fun j ↦ (hIzero (σ j)).symm)
  have hbound (n : ℤ) : (F n).2 ≤ Real.log (16 * (1 + |(n : ℝ)|) ^ 2) := by
    apply le_of_tendsto' (hpoint n)
    intro j
    simpa only [Nat.cast_natAbs, Int.cast_abs] using hInt (σ j) n
  have hIlip : LipschitzWith L (Prod.snd ∘ F) := by
    simpa only [one_mul] using LipschitzWith.prod_snd.comp hF
  have hmem : MapsTo (Prod.fst ∘ F) univ K := by
    apply mapsTo_compact_of_tendstoLocallyUniformly_of_intervalIntegral_cutoff hK hKne
      (continuous_fst.comp hF.continuous) hX (hε.comp hσ.tendsto_atTop)
      (θ := θ ∘ σ) (fun j t ↦ hout (σ j) t)
    intro a b hab
    exact (tendsto_intervalIntegral_of_le_expanding_window hT hδ hnonneg hint hpenalty
      hab.le).comp hσ.tendsto_atTop
  exact ⟨σ, Prod.fst ∘ F, Prod.snd ∘ F, hσ, hF, hconv, hmem, hI0, hbound,
    limsup_path_ratios_le_zero hIlip hbound⟩

end NLW

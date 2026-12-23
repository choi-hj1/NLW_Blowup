module

public import NLW.Scalar.BackwardCapGraphGain
public import NLW.Scalar.BackwardCapMomentInput
public import NLW.Scalar.BackwardCapTestBound
public import NLW.Scalar.BackwardCapWeight
public import NLW.Scalar.BackwardPhysicalMoments
public import NLW.Scalar.SourceSchedule

/-! # Coefficient bounds for capped physical wave estimates -/

public section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)

/-- One Fourier realization of the physical coefficients, with bounds for all
cap levels on the given time tail. -/
structure BackwardGainCoefficientData (h δ a ell : ℝ)
    (B : ST → Space) (d : Fin 3 → Fin 3 → ST → ℝ)
    (β : Fin 3 → BackwardBesselCoefficientFamily)
    (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)
    (R c : ℝ) (Lβ Hβ Lg Hg : ℕ → ℝ) : Prop where
  momentBound_nonneg : 0 ≤ R
  coercivityConstant_nonneg : 0 ≤ c
  coercivity : 1 ≤ c ^ 2 * min 1 (ell * (2 * Real.pi) ^ 2)
  drift_match : ∀ t i x,
    backwardBesselPhysicalCoefficient ((β i).constant t) ((β i).profile t) x = (B (t, x) i : ℂ)
  driftDeriv_match : ∀ t i x,
    backwardBesselPhysicalCoefficient ((β i).constantDeriv t) ((β i).profileDeriv t) x =
      ((fderiv ℝ B (t, x) (1, 0)) i : ℂ)
  metric_match : ∀ t i j x, (d i j (t, x) : ℂ) =
    backwardBesselPhysicalCoefficient ((g i j).constant t) ((g i j).profile t) x
  metricDeriv_match : ∀ t i j x,
    backwardBesselPhysicalCoefficient ((g i j).constantDeriv t) ((g i j).profileDeriv t) x =
      (fderiv ℝ (d i j) (t, x) (1, 0) : ℂ)
  drift_real : ∀ t i x,
    (backwardBesselPhysicalCoefficient ((β i).constant t) ((β i).profile t) x).im = 0
  metricConstant_real : ∀ t i j, ((g i j).constant t).im = 0
  drift_moments : ∀ t ∈ Ioi a, ∀ i,
    ‖(β i).constant t‖ ≤ R ∧ backwardBesselMoment 5 ((β i).profile t) ≤ R
  metric_moments : ∀ t ∈ Ioi a, ∀ i j,
    ‖(g i j).constant t‖ ≤ R ∧ backwardBesselMoment 4 ((g i j).profile t) ≤ R
  metricDeriv_moments : ∀ t ∈ Ioi a, ∀ i j,
    ‖(g i j).constantDeriv t‖ ≤ R ∧ backwardBesselMoment 0 ((g i j).profileDeriv t) ≤ R
  driftLow_nonneg : ∀ k, 0 ≤ Lβ k
  driftHigh_nonneg : ∀ k, 0 ≤ Hβ k
  metricLow_nonneg : ∀ k, 0 ≤ Lg k
  metricHigh_nonneg : ∀ k, 0 ≤ Hg k
  drift_commutator : ∀ ρ ≥ 1, ∀ k, ∀ t ∈ Ioi a, ∀ s : ℤ, 0 ≤ s → s ≤ 2 → ∀ i (u : L²),
    ‖backwardCapCommutator (backwardCapMap ρ (k + 1))
      (backwardBesselCoefficient s 0 ((β i).profile t)) u‖ ≤
      backwardCapInputBound (backwardCapMap ρ (k + 1)) (backwardCapMap ρ k) (Lβ k)
        (Hβ k * sourceScheduleScale h δ t ^ (-backwardCapMomentExponent k)) u
  metric_commutator : ∀ ρ ≥ 1, ∀ k, ∀ t ∈ Ioi a, ∀ i j (u : L²),
    ‖backwardCapCommutator (backwardCapMap ρ (k + 1))
      (backwardBesselCoefficient 1 0 ((g i j).profile t)) u‖ ≤
      backwardCapInputBound (backwardCapMap ρ (k + 1)) (backwardCapMap ρ k) (Lg k)
        (Hg k * sourceScheduleScale h δ t ^ (-backwardCapMomentExponent k)) u

private theorem gain_moment_le {s r : ℤ} (hs : s.natAbs ≤ r.natAbs) (f : 𝓢(Space, ℂ)) :
    backwardBesselMoment s f ≤ backwardBesselMoment r f :=
  integral_mono (integrable_backwardBesselMoment_schwartz s f)
    (integrable_backwardBesselMoment_schwartz r f) fun ξ ↦
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_japaneseBracket ξ) hs) (norm_nonneg _)

/-- Smooth real coefficients with compact remainders have a single Fourier
realization for the uniform and growing bounds at every capped order. -/
theorem exists_backwardGainPhysicalData
    {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (cβ : Fin 3 → ℝ → ℝ) (cg : Fin 3 → Fin 3 → ℝ → ℝ)
    (hcβ : ∀ i, ContDiff ℝ ∞ (cβ i)) (hcg : ∀ i j, ContDiff ℝ ∞ (cg i j))
    {K : Set Space} (hK : IsCompact K)
    (hsβ : ∀ t x, x ∉ K → ∀ i, B (t, x) i = cβ i t)
    (hsg : ∀ t x, x ∉ K → ∀ i j, d i j (t, x) = cg i j t)
    {h δ a M ell : ℝ} (hh : 0 < h) (hscale : ∀ t ∈ Ioi a, sourceScheduleScale h δ t ≤ 1)
    (hM : 0 ≤ M) (hell : 0 < ell)
    (hβc : ∀ t ∈ Ioi a, ∀ i, ‖cβ i t‖ ≤ M)
    (hgc : ∀ t ∈ Ioi a, ∀ i j, ‖cg i j t‖ ≤ M ∧ ‖deriv (cg i j) t‖ ≤ M)
    (hβjet : ∀ t ∈ Ioi a, ∀ i n, n ≤ 7 → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ B (t, y) i - cβ i t) x‖ ≤ M)
    (hgjet : ∀ t ∈ Ioi a, ∀ i j n, n ≤ 6 → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ d i j (t, y) - cg i j t) x‖ ≤ M)
    (hgdjet : ∀ t ∈ Ioi a, ∀ i j n, n ≤ 2 → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ (d i j) (t, y) (1, 0) - deriv (cg i j) t) x‖ ≤ M)
    (hsymm : ∀ q i j, d i j q = d j i q)
    (helliptic : ∀ t ∈ Ioi a, ∀ x (z : Fin 3 → ℝ),
      ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, d i j (t, x) * (z i * z j))
    {Jβ Jg : ℕ → ℝ} (hJβ : ∀ n, 0 ≤ Jβ n) (hJg : ∀ n, 0 ≤ Jg n)
    (hβgrow : ∀ t ∈ Ioi a, ∀ i n x,
      ‖iteratedFDeriv ℝ n (fun y ↦ B (t, y) i - cβ i t) x‖ ≤
        Jβ n * sourceScheduleScale h δ t ^ (-(n : ℝ) / 2))
    (hggrow : ∀ t ∈ Ioi a, ∀ i j n x,
      ‖iteratedFDeriv ℝ n (fun y ↦ d i j (t, y) - cg i j t) x‖ ≤
        Jg n * sourceScheduleScale h δ t ^ (-(n : ℝ) / 2)) :
    ∃ (β : Fin 3 → BackwardBesselCoefficientFamily) (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)
      (R c : ℝ) (Lβ Hβ Lg Hg : ℕ → ℝ), R = backwardPhysicalUniformMomentBound K M ∧
        BackwardGainCoefficientData h δ a ell B d β g R c Lβ Hβ Lg Hg := by
  obtain ⟨β, g, R, c, hRdef, hR, hc, hcoerc, hβm, hβmd, hgm, _, hgmd, hreal, hconst,
    hβ, hg, hgt, _⟩ := exists_backwardBesselPhysicalMoments hB hd cβ cg hcβ hcg hK hsβ hsg
      hM hell hβc hgc hβjet hgjet hgdjet hsymm helliptic
  have hH (t : ℝ) (ht : t ∈ Ioi a) :
      0 < sourceScheduleScale h δ t ∧ sourceScheduleScale h δ t ≤ 1 :=
    ⟨mul_pos hh (Real.exp_pos _), hscale t ht⟩
  obtain ⟨Lβ, Hβ, Lg, Hg, hL, hcomm⟩ := exists_backwardCapMomentInput β g hH hR hR
    (fun t ht i ↦ (gain_moment_le (s := 3) (r := 5) (by decide) _).trans (hβ t ht i).2)
    (fun t ht i j ↦ (gain_moment_le (s := 2) (r := 4) (by decide) _).trans (hg t ht i j).2)
    (fun i s ↦ backwardBesselMoment_grows_of_physical_match
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hB) hK (fun t x hx ↦ hsβ t x hx i)
      (β i) (fun t x ↦ hβm t i x) hH hJβ (fun t ht n x ↦ hβgrow t ht i n x) s)
    (fun i j s ↦ backwardBesselMoment_grows_of_physical_match
      (hd i j) hK (fun t x hx ↦ hsg t x hx i j)
      (g i j) (fun t x ↦ (hgm t i j x).symm) hH hJg (fun t ht n x ↦ hggrow t ht i j n x) s)
  refine ⟨β, g, R, c, Lβ, Hβ, Lg, Hg, hRdef, ⟨hR, hc, hcoerc, hβm, hβmd, hgm, hgmd, hreal, hconst,
    hβ, hg, hgt, fun k ↦ (hL k).1, fun k ↦ (hL k).2.1, fun k ↦ (hL k).2.2.1,
    fun k ↦ (hL k).2.2.2, ?_, ?_⟩⟩
  · exact fun ρ hρ k t ht ↦ (hcomm k ρ hρ t ht).1
  · exact fun ρ hρ k t ht ↦ (hcomm k ρ hρ t ht).2

section Gain

variable {h δ a ell : ℝ} {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
variable {β : Fin 3 → BackwardBesselCoefficientFamily}
variable {g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily}
variable {R c : ℝ} {Lβ Hβ Lg Hg : ℕ → ℝ}

/-- The uniform drift bounds at the order used by the capped test estimate. -/
theorem BackwardGainCoefficientData.drift_moments_two
    (data : BackwardGainCoefficientData h δ a ell B d β g R c Lβ Hβ Lg Hg) :
    ∀ t ∈ Ioi a, ∀ i, ‖(β i).constant t‖ ≤ R ∧ backwardBesselMoment 2 ((β i).profile t) ≤ R :=
  fun t ht i ↦ ⟨(data.drift_moments t ht i).1,
    (gain_moment_le (s := 2) (r := 5) (by decide) _).trans (data.drift_moments t ht i).2⟩

/-- The uniform metric bounds at the order used by the capped test estimate. -/
theorem BackwardGainCoefficientData.metric_moments_one
    (data : BackwardGainCoefficientData h δ a ell B d β g R c Lβ Hβ Lg Hg) :
    ∀ t ∈ Ioi a, ∀ i j, ‖(g i j).constant t‖ ≤ R ∧ backwardBesselMoment 1 ((g i j).profile t) ≤ R :=
  fun t ht i j ↦ ⟨(data.metric_moments t ht i j).1,
    (gain_moment_le (s := 1) (r := 4) (by decide) _).trans (data.metric_moments t ht i j).2⟩

/-- The same physical coefficient data give a capped test estimate at every
order. Its source exponent and constant are independent of the cap radius. -/
theorem BackwardGainCoefficientData.exists_weightedCapWaveTest
    (data : BackwardGainCoefficientData h δ a ell B d β g R c Lβ Hβ Lg Hg)
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hh : 0 < h) (hδ : 0 < δ) (hscale : ∀ t ∈ Ioi a, sourceScheduleScale h δ t ≤ 1)
    (hell : 0 < ell) (hsymm : ∀ q i j, d i j q = d j i q)
    (helliptic : ∀ t ∈ Ioi a, ∀ x (η : Fin 3 → ℝ),
      ell * (∑ i, η i ^ 2) ≤ ∑ i, ∑ j, d i j (t, x) * (η i * η j))
    (k : ℕ) (A b : ℝ) :
    ∃ D : ℝ, A ≤ D ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ ρ ≥ 1, ∀ z : backwardWaveTestSpace,
        let U (p t : ℝ) := sourceScheduleScale h δ t ^ (-p)
        let X := fun q ↦ backwardCappedWeight (U A) 1 k ρ q • backwardWaveSpatialFourier z q
        let V := fun q ↦ backwardCappedWeight (U A) 0 k ρ q •
          backwardWaveSpatialFourier (backwardWavePhysicalTimeDerivative z) q
        let S := fun q ↦ backwardCappedWeight (U D) 0 k ρ q • backwardWaveSpatialFourier
          (backwardTestWave B (backwardHalfDivergenceShift B b) d z) q
        let μ := backwardSourceMeasure a
        (MemLp X 2 μ ∧ MemLp V 2 μ) ∧ lpNorm X 2 μ + lpNorm V 2 μ ≤ C * lpNorm S 2 μ :=
  exists_weighted_backwardCapWaveTest_le hB hd hh hδ hscale k A b β g
    data.coercivityConstant_nonneg data.momentBound_nonneg hell data.coercivity
    data.drift_moments_two data.metric_moments_one data.metricDeriv_moments
    data.drift_match data.driftDeriv_match (fun t i j x ↦ (data.metric_match t i j x).symm)
    (fun t _ x i j ↦ hsymm (t, x) i j) helliptic Lβ Hβ Lg Hg backwardCapMomentExponent
    data.driftLow_nonneg data.driftHigh_nonneg data.metricLow_nonneg data.metricHigh_nonneg
    (fun ρ hρ j _ ↦ data.drift_commutator ρ hρ j) (fun ρ hρ j _ ↦ data.metric_commutator ρ hρ j)

/-- Restriction to a later tail keeps the same Fourier profiles and all
commutator constants. -/
theorem BackwardGainCoefficientData.mono_tail
    (data : BackwardGainCoefficientData h δ a ell B d β g R c Lβ Hβ Lg Hg)
    {a' : ℝ} (ha : a ≤ a') :
    BackwardGainCoefficientData h δ a' ell B d β g R c Lβ Hβ Lg Hg :=
  { data with
    drift_moments := fun t ht ↦ data.drift_moments t (ha.trans_lt ht)
    metric_moments := fun t ht ↦ data.metric_moments t (ha.trans_lt ht)
    metricDeriv_moments := fun t ht ↦ data.metricDeriv_moments t (ha.trans_lt ht)
    drift_commutator := fun ρ hρ k t ht ↦ data.drift_commutator ρ hρ k t (ha.trans_lt ht)
    metric_commutator := fun ρ hρ k t ht ↦ data.metric_commutator ρ hρ k t (ha.trans_lt ht) }

end Gain


local notation "Lp[" a "]" => Lp ℂ 2 (backwardSourceMeasure a)

/-- Physical spatial jets give weighted Sobolev gain on the completed inverse
graph. The Fourier realization is shared across all orders and exponents. -/
theorem backwardWavePhysicalOutputs_all_order_gain_of_physical_jets
    {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (cβ : Fin 3 → ℝ → ℝ) (cg : Fin 3 → Fin 3 → ℝ → ℝ)
    (hcβ : ∀ i, ContDiff ℝ ∞ (cβ i)) (hcg : ∀ i j, ContDiff ℝ ∞ (cg i j))
    {K : Set Space} (hK : IsCompact K)
    (hsβ : ∀ t x, x ∉ K → ∀ i, B (t, x) i = cβ i t)
    (hsg : ∀ t x, x ∉ K → ∀ i j, d i j (t, x) = cg i j t)
    {h δ γ a M ell : ℝ} {S t : ℕ → ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hS : Tendsto S atTop atTop)
    (ha : Real.log h / δ < a) (b : ℝ)
    (hM : 0 ≤ M) (hell : 0 < ell)
    (hβc : ∀ t ∈ Ioi a, ∀ i, ‖cβ i t‖ ≤ M)
    (hgc : ∀ t ∈ Ioi a, ∀ i j, ‖cg i j t‖ ≤ M ∧ ‖deriv (cg i j) t‖ ≤ M)
    (hβjet : ∀ t ∈ Ioi a, ∀ i n, n ≤ 7 → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ B (t, y) i - cβ i t) x‖ ≤ M)
    (hgjet : ∀ t ∈ Ioi a, ∀ i j n, n ≤ 6 → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ d i j (t, y) - cg i j t) x‖ ≤ M)
    (hgdjet : ∀ t ∈ Ioi a, ∀ i j n, n ≤ 2 → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ (d i j) (t, y) (1, 0) - deriv (cg i j) t) x‖ ≤ M)
    (hsymm : ∀ q i j, d i j q = d j i q)
    (helliptic : ∀ t ∈ Ioi a, ∀ x (z : Fin 3 → ℝ),
      ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, d i j (t, x) * (z i * z j))
    {Jβ Jg : ℕ → ℝ} (hJβ : ∀ n, 0 ≤ Jβ n) (hJg : ∀ n, 0 ≤ Jg n)
    (hβgrow : ∀ t ∈ Ioi a, ∀ i n x,
      ‖iteratedFDeriv ℝ n (fun y ↦ B (t, y) i - cβ i t) x‖ ≤
        Jβ n * sourceScheduleScale h δ t ^ (-(n : ℝ) / 2))
    (hggrow : ∀ t ∈ Ioi a, ∀ i j n x,
      ‖iteratedFDeriv ℝ n (fun y ↦ d i j (t, y) - cg i j t) x‖ ≤
        Jg n * sourceScheduleScale h δ t ^ (-(n : ℝ) / 2))
    (G : Lp[a] →L[ℝ] (Lp[a] × Lp[a]))
    (hgraph : closure (range (fun z : backwardWaveTestSpace ↦
      (backwardWaveEncodedRealLinear (γ := γ) b hB hd hh hδ ht hS ha z,
        (backwardWaveEncodedField (γ := γ) hh hδ ht hS ha z,
          backwardWaveEncodedTimeDerivative (γ := γ) hh hδ ht hS ha z)))) =
      (fun y ↦ G y).graph) :
    ∀ (k : ℕ) (A : ℝ), ∃ D : ℝ, A ≤ D ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ y : Lp[a],
        let W := backwardWaveWeight h δ γ S t
        let U (p s : ℝ) := sourceScheduleScale h δ s ^ (-p)
        let μ := backwardSourceMeasure a
        let F := fun q ↦ backwardBracketWeight (U D) (k : ℤ) q • backwardDecode W 1 y q
        let Z := fun q ↦ backwardBracketWeight (U A) ((k : ℤ) + 1) q • backwardDecode W 0 (G y).1 q
        let T := fun q ↦ backwardBracketWeight (U A) (k : ℤ) q • backwardDecode W 1 (G y).2 q
        MemLp F 2 μ →
          (MemLp Z 2 μ ∧ lpNorm Z 2 μ ≤ C * lpNorm F 2 μ) ∧
          (MemLp T 2 μ ∧ lpNorm T 2 μ ≤ C * lpNorm F 2 μ) := by
  obtain ⟨β, g, R, c, Lβ, Hβ, Lg, Hg, _, data⟩ := exists_backwardGainPhysicalData
    hB hd cβ cg hcβ hcg hK hsβ hsg hh (sourceScheduleScale_le_one_of_tail hh hδ ha)
    hM hell hβc hgc hβjet hgjet hgdjet hsymm helliptic hJβ hJg hβgrow hggrow
  exact backwardWavePhysicalOutputs_all_order_gain hB hd hh hδ ht hS ha b G hgraph β g
    data.coercivityConstant_nonneg data.momentBound_nonneg hell data.coercivity
    data.drift_moments_two data.metric_moments_one data.metricDeriv_moments
    data.drift_match data.driftDeriv_match (fun s i j x ↦ (data.metric_match s i j x).symm)
    (fun s _ x i j ↦ hsymm (s, x) i j) helliptic Lβ Hβ Lg Hg backwardCapMomentExponent
    data.driftLow_nonneg data.driftHigh_nonneg data.metricLow_nonneg data.metricHigh_nonneg
    data.drift_commutator data.metric_commutator

end NLW

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith

/-! # The path-tube limit argument

A limit path outside the closed set would force the defects of the approximating paths
to equal one on a common positive-length time interval.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace NLW

/-- A continuous, locally uniform limit stays in a nonempty closed set if the defects
have vanishing integrals on bounded intervals and equal one outside shrinking tubes. -/
theorem mapsTo_of_tendstoLocallyUniformly_of_intervalIntegral_tube_defect
    {ι X : Type*} [MetricSpace X] {l : Filter ι} [NeBot l]
    {K : Set X} (hK : IsClosed K) (hKne : K.Nonempty)
    {x : ℝ → X} {xApprox : ι → ℝ → X} {ε : ι → ℝ} {defect : ι → ℝ → ℝ}
    (hx : Continuous x) (hApprox : TendstoLocallyUniformly xApprox x l)
    (hε : Tendsto ε l (𝓝 0))
    (hout : ∀ i t, ε i ≤ Metric.infDist (xApprox i t) K → defect i t = 1)
    (hmass : ∀ a b : ℝ, a < b →
      Tendsto (fun i => ∫ t in a..b, defect i t) l (𝓝 0)) :
    MapsTo x univ K := by
  intro t _
  by_contra ht
  have hd : 0 < Metric.infDist (x t) K := (hK.notMem_iff_infDist_pos hKne).mp ht
  let r := Metric.infDist (x t) K / 3
  have hr : 0 < r := div_pos hd (by norm_num)
  obtain ⟨δ₁, hδ₁, hclose⟩ :=
    Metric.continuousAt_iff.mp (hx.continuousAt : ContinuousAt x t) r hr
  obtain ⟨U, hU, hApproxU⟩ := Metric.tendstoLocallyUniformly_iff.mp hApprox r hr t
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.mem_nhds_iff.mp hU
  let b := t + min δ₁ δ₂ / 2
  have htb : t < b := lt_add_of_pos_right _ (half_pos (lt_min hδ₁ hδ₂))
  have hεr : ∀ᶠ i in l, ε i < r := hε.eventually (gt_mem_nhds hr)
  have hconstant : ∀ᶠ i in l, (∫ s in t..b, defect i s) = b - t := by
    filter_upwards [hApproxU, hεr] with i hi hεi
    calc
      (∫ s in t..b, defect i s) = ∫ _ in t..b, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le htb.le]
        intro s hs
        have hst : dist s t ≤ min δ₁ δ₂ / 2 := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
          have hsb := hs.2
          dsimp [b] at hsb
          linarith only [hsb]
        have hst₁ : dist s t < δ₁ :=
          hst.trans_lt ((half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_left _ _))
        have hst₂ : dist s t < δ₂ :=
          hst.trans_lt ((half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_right _ _))
        have hxt : dist (x s) (x t) < r := hclose hst₁
        have hxi : dist (x s) (xApprox i s) < r := hi s (hball hst₂)
        have htri := dist_triangle (x t) (x s) (xApprox i s)
        rw [dist_comm (x t) (x s)] at htri
        have hdist : Metric.infDist (x t) K ≤
            Metric.infDist (xApprox i s) K + dist (x t) (xApprox i s) :=
          Metric.infDist_le_infDist_add_dist
        apply hout i s
        dsimp [r] at hxt hxi hεi
        linarith only [htri, hdist, hxt, hxi, hεi]
      _ = b - t := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have hlim : Tendsto (fun i => ∫ s in t..b, defect i s) l (𝓝 (b - t)) :=
    tendsto_const_nhds.congr' (hconstant.mono fun _ hi => hi.symm)
  exact (ne_of_gt (sub_pos.mpr htb)) (tendsto_nhds_unique hlim (hmass t b htb))

/-- For a nonempty compact set, a cutoff that vanishes outside a shrinking tube keeps
the continuous, locally uniform limit in the set when its complementary mass vanishes
on each bounded interval. -/
theorem mapsTo_compact_of_tendstoLocallyUniformly_of_intervalIntegral_cutoff
    {ι X : Type*} [MetricSpace X] {l : Filter ι} [NeBot l]
    {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    {x : ℝ → X} {xApprox : ι → ℝ → X} {ε : ι → ℝ} {θ : ι → X → ℝ}
    (hx : Continuous x) (hApprox : TendstoLocallyUniformly xApprox x l)
    (hε : Tendsto ε l (𝓝 0))
    (hout : ∀ i t, ε i ≤ Metric.infDist (xApprox i t) K → θ i (xApprox i t) = 0)
    (hmass : ∀ a b : ℝ, a < b →
      Tendsto (fun i => ∫ t in a..b, (1 - θ i (xApprox i t))) l (𝓝 0)) :
    MapsTo x univ K := by
  apply mapsTo_of_tendstoLocallyUniformly_of_intervalIntegral_tube_defect
    hK.isClosed hKne hx hApprox hε _ hmass
  intro i t ht
  rw [hout i t ht, sub_zero]

/-- For nonnegative, locally interval-integrable complementary cutoffs, it suffices to
check vanishing mass on centered intervals. -/
theorem mapsTo_compact_of_tendstoLocallyUniformly_of_centered_intervalIntegral_cutoff
    {ι X : Type*} [MetricSpace X] {l : Filter ι} [NeBot l]
    {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    {x : ℝ → X} {xApprox : ι → ℝ → X} {ε : ι → ℝ} {θ : ι → X → ℝ}
    (hx : Continuous x) (hApprox : TendstoLocallyUniformly xApprox x l)
    (hε : Tendsto ε l (𝓝 0))
    (hout : ∀ i t, ε i ≤ Metric.infDist (xApprox i t) K → θ i (xApprox i t) = 0)
    (hnonneg : ∀ i t, 0 ≤ 1 - θ i (xApprox i t))
    (hint : ∀ i (T : ℝ), 0 < T →
      IntervalIntegrable (fun t => 1 - θ i (xApprox i t)) volume (-T) T)
    (hmass : ∀ T : ℝ, 0 < T →
      Tendsto (fun i => ∫ t in -T..T, (1 - θ i (xApprox i t))) l (𝓝 0)) :
    MapsTo x univ K := by
  apply mapsTo_compact_of_tendstoLocallyUniformly_of_intervalIntegral_cutoff
    hK hKne hx hApprox hε hout
  intro a b hab
  let T := |a| + |b| + 1
  have hT : 0 < T := by dsimp [T]; linarith only [abs_nonneg a, abs_nonneg b]
  have ha : -T ≤ a := by dsimp [T]; linarith only [neg_abs_le a, abs_nonneg b]
  have hb : b ≤ T := by dsimp [T]; linarith only [le_abs_self b, abs_nonneg a]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hmass T hT) ?_ ?_
  · intro i
    exact intervalIntegral.integral_nonneg_of_forall hab.le (hnonneg i)
  · intro i
    exact intervalIntegral.integral_mono_interval ha hab.le hb
      (ae_of_all _ (hnonneg i)) (hint i T hT)

end NLW

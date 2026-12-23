module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Compactness of normalized transverse tests in moving, narrowing bands

A transverse test supported in the band `[a, a + w]` is rescaled by the band
width to the unit band, `y ↦ √w χ (a + w y)`. The rescaling is an isometry for
the project's weighted transverse norm `eLpNorm · 2 (ofReal J • volume)` and
commutes with restriction to edge layers.

Weak `L²` compactness alone allows mass to escape through the edges of the
band. The additional estimate used here is the scale-adapted derivative bound
`w ^ (3/2) ‖χ'‖ ≤ K`, i.e. the rescaled tests are uniformly `K`-Lipschitz.
Under it, an Arzelà–Ascoli argument along an ultrafilter finer than `atTop`
gives uniform and strong `L²` convergence, the limit keeps unit mass, and the mass of every test in an edge
layer of relative width `δ` is bounded by `(J δ)^{1/2} K δ`, uniformly in the
scale.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace NLW

/-- Rescaling of a transverse test from the band `[a, a + w]` to the unit band,
normalized so that the weighted `L²` norm is preserved. -/
@[expose] noncomputable def bandRescale (a w : ℝ) (χ : ℝ → ℝ) (y : ℝ) : ℝ :=
  Real.sqrt w * χ (a + w * y)

/-- A test supported in the band `[a, a + w]` rescales to a function supported in
the unit band. -/
theorem support_bandRescale_subset {a w : ℝ} (hw : 0 < w) {χ : ℝ → ℝ}
    (hs : support χ ⊆ Icc a (a + w)) : support (bandRescale a w χ) ⊆ Icc 0 1 := by
  intro y hy
  rw [mem_support, bandRescale] at hy
  obtain ⟨h1, h2⟩ := hs (mem_support.mpr (right_ne_zero_of_mul hy))
  constructor
  · nlinarith
  · nlinarith

/-- Rescaling commutes with restriction to subintervals of the band. -/
theorem bandRescale_indicator_Icc {a w : ℝ} (hw : 0 < w) (χ : ℝ → ℝ) (s t : ℝ) :
    bandRescale a w ((Icc (a + w * s) (a + w * t)).indicator χ) =
      (Icc s t).indicator (bandRescale a w χ) := by
  funext y
  have hiff : a + w * y ∈ Icc (a + w * s) (a + w * t) ↔ y ∈ Icc s t := by
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith
  by_cases hy : y ∈ Icc s t
  · rw [indicator_of_mem hy, bandRescale, bandRescale, indicator_of_mem (hiff.mpr hy)]
  · rw [indicator_of_notMem hy, bandRescale, indicator_of_notMem (mt hiff.mp hy), mul_zero]

private theorem map_affine_smul_volume {a w J : ℝ} (hw : 0 < w) :
    Measure.map (fun y : ℝ => a + w * y) (ENNReal.ofReal J • volume) =
      ENNReal.ofReal w⁻¹ • (ENNReal.ofReal J • volume) := by
  have h1 : (fun y : ℝ => a + w * y) = (fun x => a + x) ∘ (fun y => w * y) := rfl
  rw [Measure.map_smul, h1, ← Measure.map_map (measurable_const_add a) (measurable_const_mul w),
    Real.map_volume_mul_left hw.ne', Measure.map_smul,
    Measure.IsAddLeftInvariant.map_add_left_eq_self a,
    abs_of_pos (inv_pos.mpr hw), smul_smul, smul_smul, mul_comm]
  all_goals fun_prop

private theorem sqrt_mul_inv_rpow {w : ℝ} (hw : 0 < w) :
    ‖Real.sqrt w‖ₑ * ENNReal.ofReal w⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal = 1 := by
  have h2 : (1 / (2 : ℝ≥0∞)).toReal = 1 / 2 := by
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  rw [h2, Real.eNorm_eq_ofReal (Real.sqrt_nonneg w),
    ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hw.le) (by norm_num),
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg w), Real.sqrt_eq_rpow,
    ← Real.mul_rpow hw.le (inv_nonneg.mpr hw.le), mul_inv_cancel₀ hw.ne', Real.one_rpow,
    ENNReal.ofReal_one]

/-- The band rescaling preserves the weighted transverse `L²` norm. -/
theorem eLpNorm_bandRescale {a w J : ℝ} (hw : 0 < w) {χ : ℝ → ℝ} (hχ : Measurable χ) :
    eLpNorm (bandRescale a w χ) 2 (ENNReal.ofReal J • volume) =
      eLpNorm χ 2 (ENNReal.ofReal J • volume) := by
  have hh : Measurable (fun y : ℝ => a + w * y) :=
    (measurable_const_mul w).const_add a
  have hcomp : eLpNorm (χ ∘ fun y => a + w * y) 2 (ENNReal.ofReal J • volume) =
      eLpNorm χ 2 (ENNReal.ofReal w⁻¹ • (ENNReal.ofReal J • volume)) := by
    rw [← map_affine_smul_volume hw, eLpNorm_map_measure hχ.aestronglyMeasurable
      hh.aemeasurable]
  have hfun : bandRescale a w χ = Real.sqrt w • (χ ∘ fun y => a + w * y) := rfl
  have hne : ENNReal.ofReal w⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hw)).ne'
  rw [hfun, eLpNorm_const_smul, hcomp, eLpNorm_smul_measure_of_ne_zero hne, smul_eq_mul,
    ← mul_assoc, sqrt_mul_inv_rpow hw, one_mul]

/-- The scale-adapted derivative bound `w √w ‖χ'‖ ≤ K` makes the rescaled test
`K`-Lipschitz. -/
theorem lipschitzWith_bandRescale {a w : ℝ} (hw : 0 < w) {χ : ℝ → ℝ}
    (hχ : Differentiable ℝ χ) {K : ℝ≥0} (hK : ∀ x, w * Real.sqrt w * ‖deriv χ x‖ ≤ K) :
    LipschitzWith K (bandRescale a w χ) := by
  have hd : ∀ y, HasDerivAt (bandRescale a w χ)
      (Real.sqrt w * (deriv χ (a + w * y) * w)) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => a + w * y) w y := by
      simpa using ((hasDerivAt_id y).const_mul w).const_add a
    exact ((hχ _).hasDerivAt.comp y h1).const_mul (Real.sqrt w)
  apply lipschitzWith_of_nnNorm_deriv_le (fun y => (hd y).differentiableAt)
  intro y
  rw [(hd y).deriv, ← NNReal.coe_le_coe, coe_nnNorm]
  calc ‖Real.sqrt w * (deriv χ (a + w * y) * w)‖ = w * Real.sqrt w * ‖deriv χ (a + w * y)‖ := by
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg w),
          Real.norm_of_nonneg hw.le]
        ring
    _ ≤ K := hK _

/-- Mass of a function on a set where it is bounded by `M`. -/
theorem eLpNorm_indicator_le_of_abs_le {μ : Measure ℝ} {g : ℝ → ℝ} (hg : Measurable g)
    {S : Set ℝ} (hS : MeasurableSet S) {M : ℝ} (hM : ∀ y ∈ S, |g y| ≤ M) :
    eLpNorm (S.indicator g) 2 μ ≤ μ S ^ (2 : ℝ)⁻¹ * ENNReal.ofReal M := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet]
  have h := eLpNorm_le_of_ae_bound (p := 2) (μ := μ.restrict S) hg.aestronglyMeasurable
    ((ae_restrict_iff' hS).mpr (Eventually.of_forall fun y hy =>
      (Real.norm_eq_abs _).trans_le (hM y hy)))
  rwa [Measure.restrict_apply_univ, ENNReal.toReal_ofNat] at h

private theorem eq_zero_of_forall_lt {g : ℝ → ℝ} (hg : Continuous g) {c : ℝ}
    (hs : ∀ x < c, g x = 0) : g c = 0 := by
  have h1 : Tendsto g (𝓝[<] c) (𝓝 (g c)) :=
    hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto g (𝓝[<] c) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx => (hs x hx).symm)
  exact tendsto_nhds_unique h1 h2

private theorem eq_zero_of_forall_gt {g : ℝ → ℝ} (hg : Continuous g) {c : ℝ}
    (hs : ∀ x, c < x → g x = 0) : g c = 0 := by
  have h1 : Tendsto g (𝓝[>] c) (𝓝 (g c)) :=
    hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto g (𝓝[>] c) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx => (hs x hx).symm)
  exact tendsto_nhds_unique h1 h2

private theorem abs_le_of_lipschitzWith_of_eq_zero {K : ℝ≥0} {g : ℝ → ℝ}
    (hg : LipschitzWith K g) {c y δ : ℝ} (hc : g c = 0) (hy : |y - c| ≤ δ) :
    |g y| ≤ K * δ := by
  have h := hg.dist_le_mul y c
  rw [Real.dist_eq, Real.dist_eq, hc, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left hy (NNReal.coe_nonneg K))

/-- A `K`-Lipschitz function on the unit band vanishes at both edges, so its
mass in either edge layer of width `δ` is at most `(μ layer)^{1/2} K δ`. -/
theorem eLpNorm_edge_le_of_lipschitzWith {K : ℝ≥0} {g : ℝ → ℝ} (hg : LipschitzWith K g)
    (hs : support g ⊆ Icc 0 1) (μ : Measure ℝ) (δ : ℝ) :
    eLpNorm ((Icc 0 δ).indicator g) 2 μ ≤ μ (Icc 0 δ) ^ (2 : ℝ)⁻¹ * ENNReal.ofReal (K * δ) ∧
      eLpNorm ((Icc (1 - δ) 1).indicator g) 2 μ ≤
        μ (Icc (1 - δ) 1) ^ (2 : ℝ)⁻¹ * ENNReal.ofReal (K * δ) := by
  have hz : ∀ x, x ∉ Icc (0 : ℝ) 1 → g x = 0 := fun x hx => notMem_support.mp fun h => hx (hs h)
  have h0 : g 0 = 0 := eq_zero_of_forall_lt hg.continuous fun x hx => hz x fun h => by
    linarith [h.1]
  have h1 : g 1 = 0 := eq_zero_of_forall_gt hg.continuous fun x hx => hz x fun h => by
    linarith [h.2]
  refine ⟨eLpNorm_indicator_le_of_abs_le hg.continuous.measurable measurableSet_Icc
    fun y hy => abs_le_of_lipschitzWith_of_eq_zero hg h0 ?_,
    eLpNorm_indicator_le_of_abs_le hg.continuous.measurable measurableSet_Icc
    fun y hy => abs_le_of_lipschitzWith_of_eq_zero hg h1 ?_⟩
  · rw [sub_zero, abs_of_nonneg hy.1]
    exact hy.2
  · rw [abs_of_nonpos (by linarith [hy.2])]
    linarith [hy.1]

/-- Arzelà–Ascoli on the unit band: uniformly `K`-Lipschitz functions supported
in `[0, 1]` converge uniformly along a nontrivial filter finer than `atTop`. -/
theorem exists_tendstoUniformly_of_lipschitzWith_band {K : ℝ≥0} {g : ℕ → ℝ → ℝ}
    (hg : ∀ n, LipschitzWith K (g n)) (hs : ∀ n, support (g n) ⊆ Icc 0 1) :
    ∃ (l : Filter ℕ) (G : ℝ → ℝ), l.NeBot ∧ l ≤ atTop ∧ LipschitzWith K G ∧
      support G ⊆ Icc 0 1 ∧ TendstoUniformly g G l := by
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hball : ∀ x n, g n x ∈ Metric.closedBall (0 : ℝ) (K * dist x (-1)) := by
    intro x n
    have h0 : g n (-1) = 0 := notMem_support.mp fun h => by linarith [(hs n h).1]
    have h := (hg n).dist_le_mul x (-1)
    rwa [h0] at h
  have hlim : ∀ x, ∃ y, Tendsto (fun n => g n x) (↑U) (𝓝 y) := by
    intro x
    have hmem : ∀ᶠ n in (↑U : Filter ℕ), g n x ∈ Metric.closedBall (0 : ℝ) (K * dist x (-1)) :=
      Eventually.of_forall (hball x)
    obtain ⟨y, -, hy⟩ := (isCompact_closedBall (0 : ℝ) _).ultrafilter_le_nhds'
      (U.map fun n => g n x) hmem
    exact ⟨y, hy⟩
  choose G hG using hlim
  have hzero : ∀ x, x ∉ Icc (0 : ℝ) 1 → ∀ n, g n x = 0 :=
    fun x hx n => notMem_support.mp fun h => hx (hs n h)
  have hGL : LipschitzWith K G := LipschitzWith.of_dist_le_mul fun x y =>
    le_of_tendsto ((hG x).dist (hG y)) (Eventually.of_forall fun n => (hg n).dist_le_mul x y)
  have hGs : support G ⊆ Icc 0 1 := by
    intro x hx
    by_contra h
    exact hx (tendsto_nhds_unique (hG x)
      (tendsto_const_nhds.congr fun n => (hzero x h n).symm))
  refine ⟨↑U, G, inferInstance, Ultrafilter.of_le atTop, hGL, hGs, ?_⟩
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hε3 : (0 : ℝ) < ε / 3 := div_pos hε (by norm_num)
  have hδ : 0 < ε / 3 / ((K : ℝ) + 1) := div_pos hε3 hK1
  have hKδ : (K : ℝ) * (ε / 3 / ((K : ℝ) + 1)) ≤ ε / 3 := by
    have he : ((K : ℝ) + 1) * (ε / 3 / ((K : ℝ) + 1)) = ε / 3 := by
      field_simp
    calc (K : ℝ) * (ε / 3 / ((K : ℝ) + 1)) ≤ ((K : ℝ) + 1) * (ε / 3 / ((K : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = ε / 3 := he
  obtain ⟨t, -, htf, hcover⟩ :=
    finite_cover_balls_of_compact (isCompact_Icc (a := (0 : ℝ)) (b := 1)) hδ
  have hev : ∀ᶠ n in (↑U : Filter ℕ), ∀ z ∈ t, dist (g n z) (G z) < ε / 3 :=
    (eventually_all_finite htf).mpr fun z _ => Metric.tendsto_nhds.mp (hG z) _ hε3
  filter_upwards [hev] with n hn x
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (hcover hx)
    have hxz' : dist x z ≤ ε / 3 / ((K : ℝ) + 1) := (Metric.mem_ball.mp hxz).le
    have h1 := hGL.dist_le_mul x z
    have h2 := (hg n).dist_le_mul z x
    have h3 := mul_le_mul_of_nonneg_left hxz' (NNReal.coe_nonneg K)
    have h4 : dist (G z) (g n z) < ε / 3 := by rw [dist_comm]; exact hn z hz
    rw [dist_comm z x] at h2
    calc dist (G x) (g n x) ≤ dist (G x) (G z) + dist (G z) (g n z) + dist (g n z) (g n x) :=
          dist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  · rw [hzero x hx n, notMem_support.mp fun h => hx (hGs h), dist_self]
    exact hε

/-- Uniform convergence of functions supported in the unit band gives
convergence in the weighted `L²` norm whenever the band has finite measure. -/
theorem tendsto_eLpNorm_sub_of_tendstoUniformly {ι : Type*} {l : Filter ι}
    {μ : Measure ℝ} (hμ : μ (Icc 0 1) ≠ ⊤) {f : ι → ℝ → ℝ} {G : ℝ → ℝ}
    (hf : ∀ i, Measurable (f i)) (hGm : Measurable G)
    (hs : ∀ i, support (f i) ⊆ Icc 0 1) (hG : support G ⊆ Icc 0 1)
    (hU : TendstoUniformly f G l) :
    Tendsto (fun i => eLpNorm (f i - G) 2 μ) l (𝓝 0) := by
  set c := μ (Icc 0 1) ^ (2 : ℝ)⁻¹
  have hc : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hμ
  have hcont : Tendsto (fun η : ℝ => c * ENNReal.ofReal η) (𝓝 0) (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_ofReal (tendsto_id (x := 𝓝 (0 : ℝ)))) (Or.inr hc)
    rwa [ENNReal.ofReal_zero, mul_zero] at h
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨η, hη, hηpos⟩ := (((hcont.eventually (gt_mem_nhds hε)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))).exists
  filter_upwards [Metric.tendstoUniformly_iff.mp hU η hηpos] with i hi
  have hsupp : support (f i - G) ⊆ Icc 0 1 := fun x hx => by
    by_contra h
    exact hx (by rw [Pi.sub_apply, notMem_support.mp fun h' => h (hs i h'),
      notMem_support.mp fun h' => h (hG h'), sub_zero])
  rw [← indicator_eq_self.mpr hsupp]
  refine (eLpNorm_indicator_le_of_abs_le ((hf i).sub hGm) measurableSet_Icc
    fun y _ => ?_).trans hη.le
  show |f i y - G y| ≤ η
  rw [← Real.dist_eq, dist_comm]
  exact (hi y).le

/-- Strong `L²` convergence preserves the mass of normalized functions. -/
theorem eLpNorm_eq_of_tendsto_eLpNorm_sub {ι : Type*} {l : Filter ι} [l.NeBot]
    {μ : Measure ℝ} {f : ι → ℝ → ℝ} {G : ℝ → ℝ} {c : ℝ≥0∞}
    (hn : ∀ i, eLpNorm (f i) 2 μ = c)
    (ht : Tendsto (fun i => eLpNorm (f i - G) 2 μ) l (𝓝 0)) : eLpNorm G 2 μ = c := by
  have hlim : Tendsto (fun i => eLpNorm (f i - G) 2 μ + c) l (𝓝 c) := by
    have h := ht.add (tendsto_const_nhds (x := c))
    rwa [zero_add] at h
  have hlim' : Tendsto (fun i => eLpNorm (f i - G) 2 μ + eLpNorm G 2 μ) l
      (𝓝 (eLpNorm G 2 μ)) := by
    have h := ht.add (tendsto_const_nhds (x := eLpNorm G 2 μ))
    rwa [zero_add] at h
  apply le_antisymm
  · refine ge_of_tendsto' hlim fun i => ?_
    calc eLpNorm G 2 μ = eLpNorm (f i - (f i - G)) 2 μ := by rw [sub_sub_cancel]
      _ ≤ eLpNorm (f i) 2 μ + eLpNorm (f i - G) 2 μ := eLpNorm_sub_le one_le_two
      _ = eLpNorm (f i - G) 2 μ + c := by rw [hn i, add_comm]
  · refine ge_of_tendsto' hlim' fun i => ?_
    calc c = eLpNorm ((f i - G) + G) 2 μ := by rw [sub_add_cancel, hn i]
      _ ≤ eLpNorm (f i - G) 2 μ + eLpNorm G 2 μ := eLpNorm_add_le one_le_two

/-- Edge layers in the original variables: the mass of a band test in the layer of
relative width `δ` at either edge of `[a, a + w]` is at most `(μ layer)^{1/2} K δ`,
uniformly in the band position and width. -/
theorem eLpNorm_band_edge_le {J : ℝ} {K : ℝ≥0} {a w : ℝ} {χ : ℝ → ℝ} (hw : 0 < w)
    (hχ : Differentiable ℝ χ) (hs : tsupport χ ⊆ Icc a (a + w))
    (hK : ∀ x, w * Real.sqrt w * ‖deriv χ x‖ ≤ K) (δ : ℝ) :
    eLpNorm ((Icc a (a + w * δ)).indicator χ) 2 (ENNReal.ofReal J • volume) ≤
        (ENNReal.ofReal J • volume) (Icc 0 δ) ^ (2 : ℝ)⁻¹ * ENNReal.ofReal (K * δ) ∧
      eLpNorm ((Icc (a + w * (1 - δ)) (a + w)).indicator χ) 2 (ENNReal.ofReal J • volume) ≤
        (ENNReal.ofReal J • volume) (Icc (1 - δ) 1) ^ (2 : ℝ)⁻¹ * ENNReal.ofReal (K * δ) := by
  have hm : ∀ s t : ℝ, Measurable ((Icc s t).indicator χ) :=
    fun s t => hχ.continuous.measurable.indicator measurableSet_Icc
  have hedge := eLpNorm_edge_le_of_lipschitzWith (lipschitzWith_bandRescale (a := a) hw hχ hK)
    (support_bandRescale_subset hw ((subset_tsupport _).trans hs)) (ENNReal.ofReal J • volume) δ
  refine ⟨?_, ?_⟩
  · have e := eLpNorm_bandRescale (a := a) (J := J) hw (hm (a + w * 0) (a + w * δ))
    rw [bandRescale_indicator_Icc hw, mul_zero, add_zero] at e
    rw [← e]
    exact hedge.1
  · have e := eLpNorm_bandRescale (a := a) (J := J) hw (hm (a + w * (1 - δ)) (a + w * 1))
    rw [bandRescale_indicator_Icc hw, mul_one] at e
    rw [← e]
    exact hedge.2

/-- **Compactness of normalized tests in moving, narrowing transverse bands** (for Section 8; this
device occurs only in the formal development).

Let `χ n` be differentiable transverse tests supported in the bands
`[a n, a n + w n]`, normalized in the project's weighted norm
`eLpNorm · 2 (ofReal J • volume)`. The band position and width are arbitrary,
in particular the widths may tend to zero. Assume the scale-adapted
derivative bound `w ^ (3/2) ‖χ'‖ ≤ K`. Then, after rescaling by the band
width, along a nontrivial filter finer than `atTop` the tests converge
uniformly and in weighted `L²` to a `K`-Lipschitz limit supported in the unit
band, and no mass is lost: the limit is normalized. Quantitative edge control
is `eLpNorm_band_edge_le`. -/
theorem exists_tendsto_bandRescale_of_deriv_bound {J : ℝ} {K : ℝ≥0} {a w : ℕ → ℝ}
    {χ : ℕ → ℝ → ℝ} (hw : ∀ n, 0 < w n) (hχ : ∀ n, Differentiable ℝ (χ n))
    (hs : ∀ n, tsupport (χ n) ⊆ Icc (a n) (a n + w n))
    (hnorm : ∀ n, eLpNorm (χ n) 2 (ENNReal.ofReal J • volume) = 1)
    (hK : ∀ n x, w n * Real.sqrt (w n) * ‖deriv (χ n) x‖ ≤ K) :
    ∃ (l : Filter ℕ) (G : ℝ → ℝ), l.NeBot ∧ l ≤ atTop ∧ LipschitzWith K G ∧
      support G ⊆ Icc 0 1 ∧
      TendstoUniformly (fun n => bandRescale (a n) (w n) (χ n)) G l ∧
      Tendsto (fun n => eLpNorm (bandRescale (a n) (w n) (χ n) - G) 2
        (ENNReal.ofReal J • volume)) l (𝓝 0) ∧
      eLpNorm G 2 (ENNReal.ofReal J • volume) = 1 := by
  have hg : ∀ n, LipschitzWith K (bandRescale (a n) (w n) (χ n)) :=
    fun n => lipschitzWith_bandRescale (hw n) (hχ n) (hK n)
  have hgs : ∀ n, support (bandRescale (a n) (w n) (χ n)) ⊆ Icc 0 1 := fun n =>
    support_bandRescale_subset (hw n) ((subset_tsupport _).trans (hs n))
  obtain ⟨l, G, hl, hla, hGL, hGs, hU⟩ := exists_tendstoUniformly_of_lipschitzWith_band hg hgs
  have hμ : (ENNReal.ofReal J • volume : Measure ℝ) (Icc 0 1) ≠ ⊤ := by
    rw [smul_apply, Real.volume_Icc, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hL2 := tendsto_eLpNorm_sub_of_tendstoUniformly hμ (fun n => (hg n).continuous.measurable)
    hGL.continuous.measurable hgs hGs hU
  have : l.NeBot := hl
  refine ⟨l, G, hl, hla, hGL, hGs, hU, hL2, ?_⟩
  refine eLpNorm_eq_of_tendsto_eLpNorm_sub (fun n => ?_) hL2
  rw [eLpNorm_bandRescale (hw n) (hχ n).continuous.measurable, hnorm n]

end NLW

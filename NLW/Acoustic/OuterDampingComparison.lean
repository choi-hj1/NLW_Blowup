module

public import NLW.Acoustic.OuterDampingConvert
public import NLW.Acoustic.OuterDampingExactSeed
public import NLW.Acoustic.OddExponentParameter
import NLW.Acoustic.OuterDampingRadius
import NLW.Acoustic.OuterExactOverlap
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The undamped outer solution from the comparisons

Section 6.3: the comparison in the layer, the comparison beyond `s₀`, the uniqueness near the
interior graphs, and the signs and sizes along the exact phase (Section 6.4). The structure
`DampingComparisonData` collects what is used about the comparison functions for one seed. Together
with the exactness of the seed on the shell it gives, for all small `ε`, the undamped outer solution
which continues the seed. The size of the generator radius, which bounds the travelled distance, is
a consequence of (2.5).
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "MixedLetter" => AcousticMixedLetter
local notation "Chart" => ℝ × ℝ × Space
local notation "Cover" => Angles × ℝ × Space
local notation "P" => AcousticPhysicalSectionPoint

/-- Section 6.3, the comparison functions for the undamped seed `S`, with all properties used below.

* One height function `height`, decreasing in the parameter `s`. The graphs
  `s = t₀`, `ε² a₂`, `s₀` and `3 / 2` are placed as follows: `height < K` on
  `s = t₀ ≤ ε² a`; the seed is exact down to `s = ε² a₂`, since the heights there
  exceed `low`; and `low₁` separates the graph `s = ε² a₂` from the graph
  `s = s₀`, on which `height < K / 2`. The graph `s = 3 / 2` lies beyond the light
  cone.
* `transition` and `outgoing`: the comparisons `ref₁` on `a ≤ r ≤ R₁` and `ref₂` on
  `ε² R₀ ≤ s ≤ 3 / 2`, with residuals `ε ^ N₁` and `ε ^ N₂`, and the numbers of the
  propagation.
* `height_words`: the tangential derivatives of the graphs `r = a` and `r = R₀` are
  bounded by `H`.
* `seed_close` and `handover`: the derivatives of the seed minus `ref₁` on the graph `r = a`
  (Section 6.1, Proposition 6.1), and those of `ref₁ - ref₂` on the graph `s = ε² R₀`, are at most
  `ε ^ N₃` through the order `4 m + 20`.
* `budget_transition`, `budget_outgoing`, `budget_seed`: the signs and sizes of the first
  derivatives, Theorem 2, for the two comparisons with a gap `ς ≥ ε ^ q`, and for the seed with the
  gap `ς / 2`. -/
structure DampingComparisonData {n : ℕ} (pole : Fin n → UnitSphere) (ρ : Fin n → Space → UnitSphere)
    (m q N₁ N₂ N₃ : ℕ) (C₁ C₂ μ₁ μ₂ M₁ R₀ R₁ H ε α L K low c₀ C₀ A : ℝ) (Ω : Angles)
    (S : Cover → ℝ) where
  J : ℝ
  height : P → ℝ
  ref₁ : P → ℝ
  ref₂ : P → ℝ
  a : ℝ
  a₂ : ℝ
  t₀ : ℝ
  s₀ : ℝ
  low₁ : ℝ
  gap : ℝ
  margin₁ : ℝ
  margin₂ : ℝ
  lam : ℝ
  tau : ℝ
  weight : ℝ
  time₁ : ℝ
  time₂ : ℝ
  speed₁ : ℝ
  speed₂ : ℝ
  reach₁ : ℝ
  reach₂ : ℝ
  radius_eq : nullSphereRadius (α * L) = ε * J
  height_rate : ∀ x : P, fderiv ℝ height x (1, (0, 0), 0) < 0
  start_le : t₀ ≤ ε ^ 2 * a
  start_log : -(M₁ * Real.log (1 / ε)) ≤ a
  exact_le : a₂ ≤ R₀
  slab_start : s₀ ∈ Ioo (ε ^ 2 * a) (ε ^ 2 * a₂)
  height_first : ∀ (θ : Angles) (y : UnitSphere), height (t₀, θ, (y : Space)) < K
  height_exact : ∀ (θ : Angles) (y : UnitSphere), low < height (ε ^ 2 * a₂, θ, (y : Space))
  height_level : ∀ (θ : Angles) (y : UnitSphere), height (ε ^ 2 * a₂, θ, (y : Space)) ≤ low₁
  height_slab : ∀ (θ : Angles) (y : UnitSphere), low₁ < height (s₀, θ, (y : Space))
  height_slab_lt : ∀ (θ : Angles) (y : UnitSphere), height (s₀, θ, (y : Space)) < K / 2
  height_stop : ∀ (θ : Angles) (y : UnitSphere), height (3 / 2, θ, (y : Space)) < -(1 / 4 : ℝ)
  margin₁_ge : ε ^ q ≤ margin₁
  margin₂_ge : ε ^ q ≤ margin₂
  lam_mem : lam ∈ Icc (ε ^ q) 1
  tau_mem : tau ∈ Icc (ε ^ q) 1
  weight_mem : weight ∈ Icc (ε ^ q) 1
  gap_ge : ε ^ q ≤ gap
  transition : OuterExactComparison .transition (2 * (2 * m + 8 - 1)) C₁ (fun _ ↦ μ₁) 1 ε 1 q
    (ε ^ N₁) ε α L J Ω (outerExactTransitionHeight ε height) ref₁ a R₁ margin₁ time₁ speed₁ pole ρ
  outgoing : OuterExactComparison .outgoing (2 * (m - 1)) C₂ (fun s ↦ μ₂ * s) lam tau weight q
    (ε ^ N₂) ε α L J Ω height ref₂ (ε ^ 2 * R₀) (3 / 2) margin₂ time₂ speed₂ pole ρ
  time₁_pos : 0 < time₁
  time₂_pos : 0 < time₂
  speed₁_nonneg : 0 ≤ speed₁
  speed₂_nonneg : 0 ≤ speed₂
  reach₁_ge : 16 ≤ ε * reach₁
  speed₁_le : 3 * speed₁ ≤ ε * reach₁
  reach₂_ge : 16 ≤ ε * reach₂
  speed₂_le : 3 * speed₂ ≤ ε * reach₂
  reach₁_lt : outgoingReachSpeed reach₁ ε time₁ * (R₁ - a) < J / 16
  reach₂_lt : outgoingReachSpeed reach₂ ε time₂ * (3 / 2 - ε ^ 2 * R₀) < J / 16
  height_words : ∀ r, r = a ∨ r = R₀ → ∀ (θ : Angles) (y : UnitSphere) (w : List MixedLetter),
    OuterExactTangential w → 0 < w.length → w.length ≤ 4 * m + 20 →
      ‖dampingAmbientWord J (outerExactTransitionHeight ε height) w (r, (θ, (y : Space)))‖ ≤ H
  seed_close : ∀ (θ : Angles) (y : UnitSphere) (w : List MixedLetter), w.length ≤ 4 * m + 20 →
    ‖dampingAmbientWord J (fun z ↦ dampingSeedPhase S z - ref₁ z) w
      (height (ε ^ 2 * a, θ, (y : Space)), (θ, (y : Space)))‖ ≤ ε ^ N₃
  handover : ∀ (θ : Angles) (y : UnitSphere) (w : List MixedLetter), w.length ≤ 4 * m + 20 →
    ‖dampingAmbientWord J (fun z ↦ ref₁ z - ref₂ z) w
      (height (ε ^ 2 * R₀, θ, (y : Space)), (θ, (y : Space)))‖ ≤ ε ^ N₃
  budget_transition : ∀ t ∈ Ioc (ε ^ 2 * a) (ε ^ 2 * R₀), ∀ (θ : Angles) (y : UnitSphere),
    -(1 / 4) ≤ height (t, θ, (y : Space)) →
      DampingBudget ε α L c₀ C₀ A gap Ω ref₁ θ (height (t, θ, (y : Space))) y
  budget_outgoing : ∀ t ∈ Ioo (ε ^ 2 * R₀) (3 / 2), ∀ (θ : Angles) (y : UnitSphere),
    -(1 / 4) ≤ height (t, θ, (y : Space)) →
      DampingBudget ε α L c₀ C₀ A gap Ω ref₂ θ (height (t, θ, (y : Space))) y
  budget_seed : ∀ θ : Angles, ∀ κ ∈ Ioc low₁ K, ∀ y : UnitSphere,
    DampingBudget ε α L c₀ C₀ A (gap / 2) Ω (dampingSeedPhase S) θ κ y

private theorem tendsto_damping_log (M₁ : ℝ) :
    Tendsto (fun ε : ℝ ↦ ε ^ 2 * (M₁ * Real.log (1 / ε))) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun ε : ℝ ↦ ε * (M₁ * -(ε * Real.log ε))) (𝓝 0)
      (𝓝 (0 * (M₁ * -(0 * Real.log 0)))) :=
    (continuous_id.mul (continuous_const.mul Real.continuous_mul_log.neg)).tendsto 0
  rw [zero_mul] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr fun ε ↦ ?_
  rw [one_div, Real.log_inv]
  ring

/-- The graph `graph` is close to the comparison functions of the data `T`: below the first graph of the
slab, for `κ ≥ -1 / 4`, it is an exact phase `U` with `DampingExactClose` relative to `ref₁` and
`ref₂`, with the accuracy `ε ^ (4 q + 40)`, at unit directions. This is a definition, not an assertion. -/
@[expose] def DampingComparisonData.Close {n : ℕ} {pole : Fin n → UnitSphere}
    {ρ : Fin n → Space → UnitSphere} {m q N₁ N₂ N₃ : ℕ}
    {C₁ C₂ μ₁ μ₂ M₁ R₀ R₁ H ε α L K low c₀ C₀ A : ℝ} {Ω : Angles} {S : Cover → ℝ}
    (T : DampingComparisonData pole ρ m q N₁ N₂ N₃ C₁ C₂ μ₁ μ₂ M₁ R₀ R₁ H ε α L K low c₀ C₀ A Ω S)
    (graph : P → ℝ) : Prop :=
  ∃ U : P → ℝ, DampingExactClose ε α L T.J Ω T.height T.ref₁ T.ref₂ T.a R₀ (4 * q + 40) U ∧
    ∀ (θ : Angles) (y : UnitSphere) (κ : ℝ), -(1 / 4 : ℝ) ≤ κ → κ ≤ T.height (T.s₀, θ, (y : Space)) →
      ∃ t ∈ Ico T.s₀ (3 / 2), T.height (t, θ, (y : Space)) = κ ∧
        ∀ᶠ q in 𝓝 ((κ, θ, (y : Space)) : P), ‖q.2.2‖ = 1 → graph q = U q

/-- Section 6.3 and the limit `δ → 0` in Corollary 6.4: the undamped outer solution from the
comparisons. The net of caps, the order `m`, the constants of the two comparisons, `M₁`, `1 ≤ R₀ <
R₁`, the exponent `q` of the polynomial bounds and the bounds `H`, `ω₀` are fixed first. Then there
are exponents `N₁`, `N₂` of the residuals and `N₃` of the initial differences such that for all
small `ε` and every odd `p` in the rounding interval, every undamped seed which is exact on the
shell with `4 m + 20` derivatives and has comparison functions as in `DampingComparisonData` is
continued by an exact undamped outer solution with `k = 2 (m - 1)` derivatives. It continues the
seed above the height `low₁` of the data. Its heights are those of the data with the parameter
translated by `s₀ - 1`, and the graph `s = ε² a₂` lies in its slab. -/
theorem eventually_exists_continues_of_data {n : ℕ} {pole : Fin n → UnitSphere}
    {ρ : Fin n → Space → UnitSphere} (hnet : OuterExactNet pole ρ) {m : ℕ} (hm : 12 ≤ m)
    {C₁ C₂ μ₁ μ₂ ℓ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hℓ : 0 < ℓ)
    (M₁ : ℝ) {R₀ R₁ : ℝ} (hR₀ : 1 ≤ R₀) (hR : R₀ < R₁) {q : ℕ} (hq : 1 ≤ q) {H ω₀ : ℝ}
    (hH : 0 ≤ H) (hω : 0 ≤ ω₀) :
    ∃ N₁ N₂ N₃ : ℕ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p →
      |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      let α : ℝ := 2 / ((p : ℝ) - 1)
      let L := ε ^ 2 * ℓ
      0 < α → α ≤ 1 → ∀ {K low c₀ C₀ A : ℝ} {Ω : Angles} {S : Cover → ℝ},
        |Ω.1| ≤ ω₀ → |Ω.2| ≤ ω₀ → DampingSeedExact ε α L K low Ω (4 * m + 20) S →
        ∀ T : DampingComparisonData pole ρ m q N₁ N₂ N₃ C₁ C₂ μ₁ μ₂ M₁ R₀ R₁ H ε α L K low
          c₀ C₀ A Ω S,
        ∃ (D ς : ℝ) (v : OuterDampingUndamped (2 * (m - 1)) ε α L T.J 1 D Ω),
          v.height = dampingShiftHeight T.height (T.s₀ - 1) ∧ ε ^ 2 * T.a₂ - T.s₀ + 1 < D ∧
            OuterDampingContinues v K T.low₁ c₀ C₀ A ς S ∧ T.Close v.graph := by
  obtain ⟨N₁, N₂, N₃, h⟩ := eventually_exists_dampingExactPhase_of_seed hnet hm hC₁ hC₂ hμ₁ hμ₂ M₁
    hR₀ hR hq hH hω
  refine ⟨N₁, N₂, N₃, ?_⟩
  have hRD : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ^ 2 * R₀ < 3 / 2 := by
    have h : Tendsto (fun ε : ℝ ↦ ε ^ 2 * R₀) (𝓝 0) (𝓝 (0 ^ 2 * R₀)) :=
      ((continuous_pow 2).mul continuous_const).tendsto 0
    rw [zero_pow two_ne_zero, zero_mul] at h
    exact nhdsWithin_le_nhds (h.eventually (gt_mem_nhds (by norm_num)))
  filter_upwards [h, hRD, self_mem_nhdsWithin, eventually_pow_inv_le_dampingRadius hℓ (2 * q + 5),
    (tendsto_damping_log M₁).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2 ^ 19))]
    with ε hexact hRD hε hrad hlog hsmall
  intro p hp hround α L hα hα₁ K low c₀ C₀ A Ω S hΩ₁ hΩ₂ hS T
  have hε : 0 < ε := hε
  have hsmall : ε ≤ 1 / 2 ^ 19 := hsmall
  have hε₁ : ε ≤ 1 := hsmall.trans (by norm_num)
  have hε₂ : 0 < ε ^ 2 := pow_pos hε 2
  have hqp : 0 < ε ^ q := pow_pos hε q
  have hJ : (ε ^ (2 * q + 5))⁻¹ ≤ T.J := hrad p hp hround T.J T.radius_eq hα
  have hpow : 2 ^ 19 * (ε ^ (2 * q + 4))⁻¹ ≤ (ε ^ (2 * q + 5))⁻¹ := by
    have h₁ : (2 : ℝ) ^ 19 ≤ ε⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hε]
      exact hsmall.trans (le_of_eq (one_div _))
    rw [show ε ^ (2 * q + 5) = ε * ε ^ (2 * q + 4) by ring, mul_inv]
    exact mul_le_mul_of_nonneg_right h₁ (by positivity)
  have hJ₁ : 2 ^ 19 * (ε ^ (2 * q + 4))⁻¹ ≤ T.J := hpow.trans hJ
  have hinv : 1 ≤ (ε ^ (2 * q + 4))⁻¹ :=
    (one_le_inv₀ (by positivity)).mpr (pow_le_one₀ hε.le hε₁)
  have hJ₄ : 4 ≤ T.J := by linarith only [hJ₁, hinv]
  have hh := T.outgoing.height_smooth
  have hhp := T.outgoing.height_periodic
  have hanti (e : Angles × Space) := strictAnti_damping_height hh T.height_rate e
  -- The seed is exact on the first graphs.
  have hseed : OuterExactPhaseOn ε α L Ω T.height (4 * m + 20) (Icc T.t₀ (ε ^ 2 * T.a₂))
      (dampingSeedPhase S) := by
    have hκ {t : ℝ} (ht : t ∈ Icc T.t₀ (ε ^ 2 * T.a₂)) (θ : Angles) (y : UnitSphere) :
        T.height (t, θ, (y : Space)) ∈ Ioo low K :=
      ⟨(T.height_exact θ y).trans_le ((hanti (θ, (y : Space))).antitone ht.2),
        ((hanti (θ, (y : Space))).antitone ht.1).trans_lt (T.height_first θ y)⟩
    refine ⟨hS.periodic, fun t ht θ y ↦ ?_, fun t ht θ y ↦ hS.equation θ _ (hκ ht θ y) y⟩
    have hy0 : (y : Space) ≠ 0 := norm_ne_zero_iff.mp (by
      rw [mem_sphere_zero_iff_norm.mp y.property]
      exact one_ne_zero)
    exact ContDiffAt.comp (g := S) ((T.height (t, θ, (y : Space)), θ, (y : Space)) : P)
      (hS.smooth (θ, T.height (t, θ, (y : Space)), (y : Space)) (hκ ht θ y).1 hy0)
      (contDiffAt_snd.fst.prodMk (contDiffAt_fst.prodMk contDiffAt_snd.snd))
  have haa : T.a < T.a₂ :=
    lt_of_mul_lt_mul_left (T.slab_start.1.trans T.slab_start.2) hε₂.le
  have haR : T.a < R₀ := haa.trans_le T.exact_le
  obtain ⟨U, hU⟩ := hexact hε hJ₄ T.radius_eq hα.le hα₁ hΩ₁ hΩ₂ T.start_log haR T.margin₁_ge T.margin₂_ge
    T.lam_mem.1 T.lam_mem.2 T.tau_mem.1 T.tau_mem.2 T.weight_mem.1 T.weight_mem.2 T.gap_ge
    T.height_rate T.transition T.outgoing T.time₁_pos T.time₂_pos T.speed₁_nonneg T.speed₂_nonneg
    T.reach₁_ge T.speed₁_le T.reach₂_ge T.speed₂_le T.reach₁_lt T.reach₂_lt T.height_words hseed
    T.start_le haa T.exact_le T.seed_close T.handover
  have hlen : 3 / 2 - T.s₀ ≤ 2 := by
    have h₁ : -(ε ^ 2 * (M₁ * Real.log (1 / ε))) ≤ ε ^ 2 * T.a := by
      have := mul_le_mul_of_nonneg_left T.start_log hε₂.le
      linarith only [this]
    have h₂ : ε ^ 2 * (M₁ * Real.log (1 / ε)) < 1 / 2 := hlog
    linarith only [h₁, h₂, T.slab_start.1]
  have hreach : 2 ^ 18 * (ε ^ (q + 2))⁻¹ * (3 / 2 - T.s₀) ≤ ε ^ (q + 2) * T.J := by
    have hp₂ : 0 < ε ^ (q + 2) := pow_pos hε _
    have h₁ : 2 ^ 18 * (ε ^ (q + 2))⁻¹ * (3 / 2 - T.s₀) ≤ 2 ^ 18 * (ε ^ (q + 2))⁻¹ * 2 :=
      mul_le_mul_of_nonneg_left hlen (by positivity)
    have h₂ : ε ^ (q + 2) * (2 ^ 19 * (ε ^ (2 * q + 4))⁻¹) = 2 ^ 18 * (ε ^ (q + 2))⁻¹ * 2 := by
      rw [show ε ^ (2 * q + 4) = ε ^ (q + 2) * ε ^ (q + 2) by ring, mul_inv]
      field_simp
    exact h₁.trans (h₂.symm.le.trans (mul_le_mul_of_nonneg_left hJ₁ hp₂.le))
  obtain ⟨D, v, hvh, hD, hv, hvU⟩ := hU.exists_continues (K := K) (low := T.low₁) hε hJ₄ T.radius_eq
    (by omega) hh hhp T.height_rate T.height_stop T.start_le T.exact_le hRD
    (fun z hz hz0 ↦ (hS.mono (by omega : 2 * (m - 1) ≤ 4 * m + 20)).smooth z
      (((T.height_exact (0, 0) ⟨EuclideanSpace.single 0 1, by simp⟩).trans_le
        (T.height_level _ _)).trans hz) hz0) hS.periodic T.slab_start T.height_slab
    T.height_slab_lt T.height_level (pow_pos hε _) (inv_pos.mpr (pow_pos hε _)) hreach
    (hqp.trans_le T.gap_ge) T.budget_transition T.budget_outgoing T.budget_seed
  refine ⟨D, _, v, hvh, lt_of_le_of_lt ?_ hD, hv, U, hU.close, hvU⟩
  have h₁ := mul_le_mul_of_nonneg_left T.exact_le hε₂.le
  linarith only [h₁]

/-- Section 6.3 and the limit `δ → 0` in Corollary 6.4: the undamped outer solution from the
comparisons. The net of caps, the order `m`, the constants of the two comparisons, `M₁`, `1 ≤ R₀ <
R₁`, the exponent `q` of the polynomial bounds and the bounds `H`, `ω₀` are fixed first. Then there
are exponents `N₁`, `N₂` of the residuals and `N₃` of the initial differences such that for all
small `ε` and every odd `p` in the rounding interval, every undamped seed which is exact on the
shell with `4 m + 20` derivatives and has comparison functions as in `DampingComparisonData` is
continued by an exact undamped outer solution with `k = 2 (m - 1)` derivatives. Its first graph lies
above a height `low₁ > low`. -/
theorem eventually_exists_continues_of_comparison {n : ℕ} {pole : Fin n → UnitSphere}
    {ρ : Fin n → Space → UnitSphere} (hnet : OuterExactNet pole ρ) {m : ℕ} (hm : 12 ≤ m)
    {C₁ C₂ μ₁ μ₂ ℓ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hℓ : 0 < ℓ)
    (M₁ : ℝ) {R₀ R₁ : ℝ} (hR₀ : 1 ≤ R₀) (hR : R₀ < R₁) {q : ℕ} (hq : 1 ≤ q) {H ω₀ : ℝ}
    (hH : 0 ≤ H) (hω : 0 ≤ ω₀) :
    ∃ N₁ N₂ N₃ : ℕ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p →
      |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      let α : ℝ := 2 / ((p : ℝ) - 1)
      let L := ε ^ 2 * ℓ
      0 < α → α ≤ 1 → ∀ {K low c₀ C₀ A : ℝ} {Ω : Angles} {S : Cover → ℝ},
        |Ω.1| ≤ ω₀ → |Ω.2| ≤ ω₀ → DampingSeedExact ε α L K low Ω (4 * m + 20) S →
        Nonempty (DampingComparisonData pole ρ m q N₁ N₂ N₃ C₁ C₂ μ₁ μ₂ M₁ R₀ R₁ H ε α L K low
          c₀ C₀ A Ω S) →
        ∃ (low₁ J D ς : ℝ) (v : OuterDampingUndamped (2 * (m - 1)) ε α L J 1 D Ω),
          low < low₁ ∧ low₁ < K / 2 ∧ OuterDampingContinues v K low₁ c₀ C₀ A ς S := by
  obtain ⟨N₁, N₂, N₃, h⟩ := eventually_exists_continues_of_data hnet hm hC₁ hC₂ hμ₁ hμ₂ hℓ M₁ hR₀
    hR hq hH hω
  refine ⟨N₁, N₂, N₃, h.mono fun ε h ↦ ?_⟩
  intro p hp hround α L hα hα₁ K low c₀ C₀ A Ω S hΩ₁ hΩ₂ hS ⟨T⟩
  obtain ⟨D, ς, v, -, -, hv, -⟩ := h p hp hround hα hα₁ hΩ₁ hΩ₂ hS T
  let y₀ : UnitSphere := ⟨EuclideanSpace.single 0 1, by simp⟩
  exact ⟨T.low₁, T.J, D, ς, v, (T.height_exact (0, 0) y₀).trans_le (T.height_level _ _),
    (T.height_slab (0, 0) y₀).trans (T.height_slab_lt _ _), hv⟩

end NLW

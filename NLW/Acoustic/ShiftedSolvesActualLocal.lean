module

public import NLW.Acoustic.GraphTrialSeedFamily
public import NLW.Acoustic.OuterDampingSeedBase
public import NLW.Acoustic.ShiftedCloseInterior
public import NLW.Acoustic.ShiftedWeakToClassical
public import NLW.Acoustic.TiltedTimeLevel
import NLW.Acoustic.GraphFullConeMargin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The shifted operator of the glued base and of a trial field

Proposition 6.1, Corollary 6.4 and Theorem 3(i). The shifted operator at a point depends only on the
germ of the graph. If the outer profile of a glued base is the seed of its ball field at null
heights above a level, with a level `0 < k`, `α L k < 1`, then on the corresponding cylinder of the
hyperboloidal coordinates the graphs of the base and of the seed graph of the ball field have the
same germs, so their shifted operators agree. -/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "ST" => ℝ × Space
local notation "Cover" => Angles × ℝ × Space

/-- The glued graph of a trial field: the radial background with the correction `f` on the ball and,
below the null height `K`, the outer seed of `f` with the nonradial approximation `P`. -/
@[expose] def seedTrialBase (α L K ε : ℝ) (g : ℝ → ℝ) (P : Cover → ℝ) (f : Slow → ℝ) : Slow → ℝ :=
  graphTrialGluedBase α L K ε (hyperboloidReferenceHeight g) f
    (dampingSeed α L K ε (seedRadialPotential α L g) P f)

section Graph

variable {α δ γ : ℝ} {rate : Angles} {e : OrthonormalBasis (Fin 3) ℝ Space}

/-- The shifted operator at a point depends only on the germ of the graph. -/
theorem shiftedInteriorChartOperator_graph_congr {g g' u : Slow → ℝ} {z : Slow}
    (h : g =ᶠ[𝓝 z] g') : shiftedInteriorChartOperator α δ γ rate e
      (fun η ↦ graphTrialBallSlowSlice rate η g) u z =
        shiftedInteriorChartOperator α δ γ rate e
          (fun η ↦ graphTrialBallSlowSlice rate η g') u z := by
  have hc : Continuous fun w : ST ↦ ((w.1 • rate + z.1, w.2) : Slow) :=
    ((continuous_fst.smul continuous_const).add continuous_const).prodMk continuous_snd
  have ht : Tendsto (fun w : ST ↦ ((w.1 • rate + z.1, w.2) : Slow)) (𝓝 ((0, z.2) : ST)) (𝓝 z) := by
    refine (hc.tendsto ((0, z.2) : ST)).trans_eq (congrArg 𝓝 ?_)
    exact Prod.ext (by simp) rfl
  have hs : graphTrialBallSlowSlice rate z.1 g =ᶠ[𝓝 ((0, z.2) : ST)]
      graphTrialBallSlowSlice rate z.1 g' := ht.eventually h
  have h₁ := hs.fderiv (𝕜 := ℝ)
  have hF : shiftedInteriorChartGraphFirst e (fun η ↦ graphTrialBallSlowSlice rate η g) z =
      shiftedInteriorChartGraphFirst e (fun η ↦ graphTrialBallSlowSlice rate η g') z := by
    simp only [shiftedInteriorChartGraphFirst, acousticInteriorCartesianFirst, h₁.eq_of_nhds]
  have hS : shiftedInteriorChartGraphSecond e (fun η ↦ graphTrialBallSlowSlice rate η g) z =
      shiftedInteriorChartGraphSecond e (fun η ↦ graphTrialBallSlowSlice rate η g') z := by
    simp only [shiftedInteriorChartGraphSecond, acousticInteriorCartesianSecond, h₁.eq_of_nhds,
      h₁.fderiv_eq]
  have hC (i : Option (Fin 3)) : shiftedInteriorChartColumn rate e (fun x ↦ seedTensor α
      (shiftedInteriorChartGraphFirst e (fun η ↦ graphTrialBallSlowSlice rate η g) x)) i z =
        shiftedInteriorChartColumn rate e (fun x ↦ seedTensor α
          (shiftedInteriorChartGraphFirst e
            (fun η ↦ graphTrialBallSlowSlice rate η g') x)) i z := by
    cases i <;> simp only [shiftedInteriorChartColumn, hF]
  simp only [shiftedInteriorChartOperator, shiftedInteriorChartLower, hF, hS, hC]

end Graph

section Level

variable {α L K ε : ℝ}

/-- A glued base whose outer profile is the seed of its ball field at the null heights between the
level `k` and `K` is the graph of this field at the points with null height above `k`. -/
theorem seedDampingBase_eq_trialBase (hl : 0 < α * L) (hK : 0 < K) {g : ℝ → ℝ} {P : Cover → ℝ}
    {fb : ℝ → Slow → ℝ} {Gc : ℝ → Cover → ℝ} {δ k : ℝ}
    (h : ∀ θ : Angles, ∀ κ ∈ Ioo k K, ∀ y : UnitSphere, Gc δ (θ, κ, (y : Space)) =
      dampingSeed α L K ε (seedRadialPotential α L g) P (fb δ) (θ, κ, (y : Space)))
    {z : Slow} (hz : k < tiltedNullHeight (α * L) z.2) :
    seedDampingBase α L K ε g fb Gc δ z = seedTrialBase α L K ε g P (fb δ) z := by
  unfold seedDampingBase seedTrialBase graphTrialGluedBase seedSimilarityGraph
  by_cases hr : ‖z.2‖ ≤ interiorSimilarityRadius α L K
  · simp only [hr, ite_true]
  · have hκ : tiltedNullHeight (α * L) z.2 < K := by
      have hn := norm_nonneg z.2
      have h₁ : 0 < 1 + α * L * K := by positivity
      rw [not_le, interiorSimilarityRadius, div_lt_iff₀ h₁] at hr
      rw [tiltedNullHeight_eq, div_lt_iff₀ (by positivity)]
      linarith
    simp only [hr, ite_false]
    unfold outerSimilarityGraph
    exact congrArg (fun t ↦ α * t + _) (h z.1 _ ⟨hz, hκ⟩ (sphereNormalize z.2))

/-- The null height is a continuous function of the hyperboloidal coordinates. -/
theorem continuous_nullHeight_hyperboloid (hl : 0 < α * L) :
    Continuous fun z : Slow ↦ tiltedNullHeight (α * L) (acousticHyperboloidToSimilarity z.2) := by
  have h : Continuous fun z : Slow ↦ ‖acousticHyperboloidToSimilarity z.2‖ :=
    ((contDiff_acousticHyperboloidToSimilarity (m := 0)).continuous.comp continuous_snd).norm
  simp only [tiltedNullHeight_eq]
  exact (continuous_const.sub h).div (continuous_const.mul (continuous_const.add h)) fun z ↦
    (mul_pos hl (by positivity)).ne'

/-- The radius in similarity variables of the sphere with null height `k`. -/
@[expose] def levelRadius (l k : ℝ) : ℝ := (1 - l * k) / (1 + l * k)

theorem levelRadius_mem {l k : ℝ} (hl : 0 < l) (hk : 0 < k) (hlk : l * k < 1) :
    levelRadius l k ∈ Ioo (0 : ℝ) 1 := by
  have h : 0 < l * k := mul_pos hl hk
  refine ⟨div_pos (by linarith) (by positivity), ?_⟩
  rw [levelRadius, div_lt_one (by positivity)]
  linarith

theorem nullHeight_levelRadius {l k : ℝ} (hl : 0 < l) (hk : 0 < k) :
    (nullPlaneCoords l 1 (levelRadius l k)).2 = k := by
  change (1 - (1 - l * k) / (1 + l * k)) / (l * (1 + (1 - l * k) / (1 + l * k))) = k
  have h₁ : 1 + l * k ≠ 0 := by positivity
  field_simp
  ring

/-- The radius in the hyperboloidal coordinates of the sphere with similarity radius `r`. -/
@[expose] def hyperboloidRadiusOf (r : ℝ) : ℝ := r / √(1 - r ^ 2)

theorem hyperboloidRadiusOf_lt {r r' : ℝ} (hr : 0 ≤ r) (h : r < r') (hr' : r' < 1) :
    hyperboloidRadiusOf r < hyperboloidRadiusOf r' := by
  have h₁ : r ^ 2 < r' ^ 2 := pow_lt_pow_left₀ h hr two_ne_zero
  have h₂ : r' ^ 2 < 1 := pow_lt_one₀ (hr.trans h.le) hr' two_ne_zero
  have h₃ : 0 < √(1 - r' ^ 2) := Real.sqrt_pos.2 (by linarith)
  have h₄ : √(1 - r' ^ 2) ≤ √(1 - r ^ 2) := Real.sqrt_le_sqrt (by linarith)
  exact div_lt_div₀ h h₄ (hr.trans h.le) h₃

/-- The points of the cylinder of the hyperboloidal radius of the level `k` have null height above
`k`. -/
theorem level_lt_nullHeight (hl : 0 < α * L) {k : ℝ} (hk : 0 < k) (hlk : α * L * k < 1) {Y : Space}
    (hY : ‖Y‖ < hyperboloidRadiusOf (levelRadius (α * L) k)) :
    k < tiltedNullHeight (α * L) (acousticHyperboloidToSimilarity Y) := by
  obtain ⟨h₀, h₁⟩ := levelRadius_mem hl hk hlk
  set r := levelRadius (α * L) k with hr
  have hs : 0 < 1 - r ^ 2 := sub_pos.2 (pow_lt_one₀ h₀.le h₁ two_ne_zero)
  have hn : ‖acousticHyperboloidToSimilarity Y‖ < r := by
    have h₂ : 0 < √(1 + ‖Y‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
    rw [acousticHyperboloidToSimilarity, norm_smul, norm_inv, Real.norm_of_nonneg h₂.le,
      inv_mul_lt_iff₀ h₂]
    have h₃ : ‖Y‖ ^ 2 * (1 - r ^ 2) < r ^ 2 := by
      have h₄ := pow_lt_pow_left₀ hY (norm_nonneg Y) two_ne_zero
      rw [hyperboloidRadiusOf, div_pow, Real.sq_sqrt hs.le, lt_div_iff₀ hs] at h₄
      exact h₄
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  have hnr : ‖r • (sphereNormalize Y : Space)‖ = r := by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 (sphereNormalize Y).2, mul_one,
      Real.norm_of_nonneg h₀.le]
  have h₅ := tiltedNullHeight_lt hl (hn.trans_eq hnr.symm)
  rwa [tiltedNullHeight, hnr, nullHeight_levelRadius hl hk] at h₅

/-- On the cylinder of the level `k` the hyperboloid graphs of the glued base and of the trial field
have the same germs. -/
theorem hyperboloidGraph_eventuallyEq_trial (hl : 0 < α * L) (hK : 0 < K) {g : ℝ → ℝ}
    {P : Cover → ℝ}
    {fb : ℝ → Slow → ℝ} {Gc : ℝ → Cover → ℝ} {δ k : ℝ} (hk : 0 < k) (hlk : α * L * k < 1)
    (h : ∀ θ : Angles, ∀ κ ∈ Ioo k K, ∀ y : UnitSphere, Gc δ (θ, κ, (y : Space)) =
      dampingSeed α L K ε (seedRadialPotential α L g) P (fb δ) (θ, κ, (y : Space)))
    {z : Slow} (hz : ‖z.2‖ < hyperboloidRadiusOf (levelRadius (α * L) k)) :
    hyperboloidBaseGraph (seedDampingBase α L K ε g fb Gc δ) =ᶠ[𝓝 z]
      hyperboloidBaseGraph (seedTrialBase α L K ε g P (fb δ)) := by
  filter_upwards [(continuous_nullHeight_hyperboloid hl).continuousAt.eventually
    (lt_mem_nhds (level_lt_nullHeight hl hk hlk hz))] with w hw
  unfold hyperboloidBaseGraph
  rw [seedDampingBase_eq_trialBase hl hK h (z := (w.1, acousticHyperboloidToSimilarity w.2)) hw]

end Level

end NLW

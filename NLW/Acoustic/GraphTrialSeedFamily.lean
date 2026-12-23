module

public import NLW.Acoustic.GraphJoinDampingFamily
public import NLW.Acoustic.GraphTrialOrderedInputs
import all NLW.Acoustic.GraphTrialGluedBase
import NLW.Acoustic.InteriorCartesianLinearization
import NLW.Radial.CutScale
import NLW.Radial.ScaleLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A damping family of glued seed bases

Input (A) of `exists_finite_time_blowup_of_plateau_limit_measures_family`
(`GraphJoinDampingFamily.lean`) as a family in the damping `δ` (Theorem 2: solutions `ψ_δ` for `0 ≤
δ ≤ δ_*` which converge to `ψ_0` and satisfy the bounds with constants independent of `δ`).

* `seedDampingBase`: the glued base built from a family of ball fields
  `fb δ` and outer profiles `Gc δ` over the radial background.
* `SeedDampingFamily`: the remaining facts: nondegenerate parameters, the
  scaled correction data for every `δ ∈ (0, δ₁]` (common periods, rate,
  budgets), an arbitrary undamped member (seam identity and regularity only),
  a `C⁴⁸` bound `C δ` for `fb δ - fb 0` in the regular chart, and
  continuous dependence of the continued outer evolution on `δ` in `C⁴⁸`.
* `GluedSeedData.graphJoinBaseInputs_explicitMargin`: group (A) with the
  explicit margin of `gluedGraph_full_cone_margin`, which does not depend on
  `δ`; hence a common margin for the whole family.
* `SeedDampingFamily.familyInputs`: both hypotheses
  `GraphJoinBaseFamilyC48Limit` and the family of `GraphJoinBaseInputs`.
* `eventually_seedDampingFamily_inputs`: the same for all small `ε`, with the
  background facts discharged by `eventually_exists_graphTrialSeedBackground`.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff RealInnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space

/-- The glued base of the damping family at the damping `δ`. -/
@[expose] noncomputable def seedDampingBase (α L K ε : ℝ) (g : ℝ → ℝ) (fb : ℝ → Slow → ℝ)
    (Gc : ℝ → Angles × ℝ × Space → ℝ) (δ : ℝ) : Slow → ℝ :=
  graphTrialGluedBase α L K ε (hyperboloidReferenceHeight g) (fb δ) (Gc δ)

/-- The remaining facts on a damping family of seeds (Proposition 6.1 and Corollary 6.4). The
parameters are nondegenerate (`0 < α`, `0 < L`, `α L < 1`, `0 < K`, `α L K ≤ 1/2`, `0 < ε`, `0 ≤ B`,
`0 < c₀`, `0 ≤ C₀`, `1 < r`, `0 < δ₁`). For `δ ∈ (0, δ₁]` the scaled correction data hold with
common periods, rate and budgets. The member `δ = 0` is an arbitrary undamped member (the limit `δ →
0`, with the phase `g^app + (α ε / 2) f₀`, where `f₀` is in general not zero): only what the `C⁴⁸`
limit needs is recorded, namely its seam identity, the regularity of its ball field in the regular
chart and of its outer graph. The ball fields satisfy `fb δ - fb 0 = O(δ)` in `C⁴⁸` in the regular
chart, and the continued outer graph depends continuously on `δ` in `C⁴⁸` on the cylinder of radius
`r` (Gronwall for the continuation). -/
structure SeedDampingFamily (α L K ε δ₁ B c₀ C₀ A L₁ L₂ r : ℝ) (Ω : Angles) (g : ℝ → ℝ)
    (H d : ℝ → ℝ → ℝ) (fb : ℝ → Slow → ℝ) (Gc F : ℝ → Angles × ℝ × Space → ℝ) :
    Prop where
  /-- The exponent parameter is positive. -/
  alpha_pos : 0 < α
  /-- The scale is positive. -/
  scale_pos : 0 < L
  /-- `α L < 1`. -/
  alpha_mul_scale_lt_one : α * L < 1
  /-- The cut is positive. -/
  cut_pos : 0 < K
  /-- The seam lies inside the light cone. -/
  scale_cut : α * L * K ≤ 1 / 2
  /-- The amplitude parameter is positive. -/
  eps_pos : 0 < ε
  /-- The correction bound is nonnegative. -/
  bound_nonneg : 0 ≤ B
  /-- The lower outer budget is positive. -/
  outer_lower_pos : 0 < c₀
  /-- The upper outer budget is nonnegative. -/
  outer_upper_nonneg : 0 ≤ C₀
  /-- The convergence radius lies beyond the light cone. -/
  one_lt_radius : 1 < r
  /-- The damping cap is positive. -/
  cap_pos : 0 < δ₁
  /-- The scaled correction data at every damping `δ ∈ (0, δ₁]`. -/
  correction : ∀ δ ∈ Ioc 0 δ₁, GluedSeedScaledCorrectionData α L K ε δ B c₀ C₀ A L₁ L₂ Ω
    (H δ) (d δ) (seedRadialPotential α L g) (hyperboloidReferenceHeight g) (fb δ) (Gc δ) (F δ)
  /-- The seam identity of the undamped member. -/
  zero_overlap : ∀ θ : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ ang : UnitSphere,
    hyperboloidReferenceHeight g (Real.sinh (radialXi α L κ) • (ang : Space)) +
        (α * ε / 2) * fb 0 (θ, Real.sinh (radialXi α L κ) • (ang : Space)) =
      radialXi α L κ + α * Gc 0 (θ, κ, (ang : Space))
  /-- Regularity of the undamped ball field in the regular chart. -/
  zero_ball_regular : ∀ z : Slow, ‖z.2‖ ≤ interiorSimilarityRadius α L K →
    ContDiffAt ℝ ((48 : ℕ) : ℕ∞ω) (fb 0) (z.1, similarityToHyperboloid z.2)
  /-- Regularity of the undamped outer graph. -/
  outer_zero_regular : ∀ z : Slow, interiorSimilarityRadius α L K < ‖z.2‖ →
    ContDiffAt ℝ ((48 : ℕ) : ℕ∞ω) (fun z : Slow ↦ outerSimilarityGraph α L
      (fun q : ℝ × ℝ × Space ↦ Gc 0 (z.1, q.2)) (0, z.2)) z
  /-- `fb δ - fb 0` is `O(δ)` in `C⁴⁸` in the regular chart. -/
  ball_lipschitz : ∃ C ≥ (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁, ∀ j ≤ (48 : ℕ), ∀ z : ST,
    ‖z.2‖ ≤ interiorSimilarityRadius α L K →
    ‖iteratedFDeriv ℝ j
      (fun w : ST ↦ fb δ (w.1 • (ε⁻¹ • Ω), similarityToHyperboloid w.2) -
        fb 0 (w.1 • (ε⁻¹ • Ω), similarityToHyperboloid w.2)) z‖ ≤ C * δ
  /-- Continuous dependence of the continued outer graph on `δ` in `C⁴⁸`. -/
  outer_continuous : ∀ τ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∀ j ≤ (48 : ℕ),
    ∀ z : ST, interiorSimilarityRadius α L K < ‖z.2‖ → ‖z.2‖ < r →
    ‖iteratedFDeriv ℝ j (fun w : ST ↦
      outerSimilarityGraph α L (fun q : ℝ × ℝ × Space ↦ Gc δ (w.1 • (ε⁻¹ • Ω), q.2)) (0, w.2) -
      outerSimilarityGraph α L (fun q : ℝ × ℝ × Space ↦ Gc 0 (w.1 • (ε⁻¹ • Ω), q.2))
        (0, w.2)) z‖ ≤ τ

theorem le_trialWaveBallOrder_two_add_three : 48 ≤ trialWaveBallOrder 2 + 3 := by
  unfold trialWaveBallOrder
  omega

/-- **Group (A) with an explicit margin** (Theorem 2): the margin `min (c α / 8) (m / (L (1 + R)² 2
(1 + M / L)))` of `gluedGraph_full_cone_margin` works; it does not depend on `δ`. -/
theorem GluedSeedData.graphJoinBaseInputs_explicitMargin {p : ℕ}
    {L K ε δ B c m M A L₁ L₂ : ℝ} {Ω : Angles} {H d Gb : ℝ → ℝ} {gb : Space → ℝ}
    {fb : Slow → ℝ} {Gc F : Angles × ℝ × Space → ℝ}
    (hS : GluedSeedData (2 / ((p : ℝ) - 1)) L K ε δ B c m M A L₁ L₂ Ω H d Gb gb fb Gc F) :
    let α := 2 / ((p : ℝ) - 1)
    let η := min (c * α / 8)
      (m / (L * (1 + fullConeSimilarityRadius α L) ^ 2 * (2 * (1 + M / L))))
    0 < η ∧ GraphJoinBaseInputs p (ε⁻¹ • Ω) L₁ L₂ δ (fullConeSimilarityRadius α L) η
      (graphTrialGluedBase α L K ε gb fb Gc) := by
  intro α η
  obtain ⟨η', h₁, h₂, h₃, h₄, -, h₆, h₇, h₈, h₉⟩ := hS.graphJoinBaseInputs_fullCone (p := p)
  let r : Angles := ε⁻¹ • Ω
  have hid := graphTrialGluedBase_overlap_identity (α := α) (L := L) (ε := ε)
    hS.background_overlap hS.glue hS.outer_overlap
  have hmatch (θ : Angles) (z : ℝ × Space)
      (hz : (nullPlaneCoords (α * L) 1 ‖z.2‖).2 ∈ Ioo (K / 2) (2 * K)) :
      interiorSimilarityGraph
          (seedBallGraph α ε gb (fun w : ℝ × Space ↦ fb (w.1 • r + θ, w.2))) z =
        outerSimilarityGraph α L (fun q : ℝ × ℝ × Space ↦ Gc (q.1 • r + θ, q.2)) z :=
    ballGraph_eq_outerGraph_on_overlap (a := z.1) (y := z.2) hS.alpha_pos hS.scale_pos
      hS.cut_pos hS.scale_cut (hid (z.1 • r + θ)) hz
  have hint (θ : Angles) (t : ℝ) (_ : t > -1) (y : Space)
      (hy : ‖y‖ ≤ interiorSimilarityRadius α L K) :=
    gluedBase_interior_shift (gb := gb) (c := c) (α := α) (B := B) (t := t)
      (x := similarityToHyperboloid y)
      (v := fun z : ℝ × Space ↦ fb (z.1 • r + θ, z.2))
      (w := fun z : ℝ × Space ↦ fb (z.1 • r + (t • r + θ), z.2))
      (by funext z; simp only [Prod.fst_add, Prod.snd_add, add_zero, add_smul, add_assoc])
      (hS.interior_budget (t • r + θ) y hy)
  have hout (θ : Angles) (t : ℝ) (_ : t > -1) (κ : ℝ) (hκ : κ ∈ Icc (-(1 / 4 : ℝ)) K)
      (ang : UnitSphere) :=
    gluedBase_outer_shift (α := α) (L := L) (m := m) (M := M) (A := A) (t := t)
      (κ := κ) (ang := ang)
      (V := fun q : ℝ × ℝ × Space ↦ Gc (q.1 • r + θ, q.2))
      (W := fun q : ℝ × ℝ × Space ↦ Gc (q.1 • r + (t • r + θ), q.2))
      (by funext q; simp only [Prod.fst_add, Prod.snd_add, add_zero, add_smul, add_assoc])
      (hS.outer_budget (t • r + θ) κ hκ ang)
  have hmargin (θ : Angles) := gluedGraph_full_cone_margin (a₀ := -1) hS.alpha_pos
    hS.scale_pos hS.alpha_mul_scale_lt_one hS.cut_pos hS.scale_cut hS.eps_pos.le
    hS.bound_nonneg hS.gap_pos hS.small hS.budget hS.outer_lower_pos hS.outer_small
    hS.outer_upper_nonneg (hmatch θ) (hint θ) (hout θ)
  refine ⟨(hmargin 0).2.1, h₁, h₂, h₃, h₄, (hmargin 0).2.1, h₆, h₇,
    fun θ y hy ↦ ⟨?_, (h₈ θ y hy).2⟩, h₉⟩
  obtain ⟨hgap, -, -⟩ := (hmargin θ).2.2 (0, y) ⟨by norm_num, hy⟩
  have hfun : (fun x ↦ graphTrialGluedBase α L K ε gb fb Gc (θ, x)) = fun u ↦
      seedSimilarityGraph α L K
        (seedBallGraph α ε gb (fun w : ℝ × Space ↦ fb (w.1 • r + θ, w.2)))
        (fun q : ℝ × ℝ × Space ↦ Gc (q.1 • r + θ, q.2)) (0, u) := by
    funext x
    rw [← graphTrialGluedBase_slice α L K ε r θ gb fb Gc]
    simp only [graphTrialBallSlowSlice, zero_smul, zero_add]
  dsimp only
  rw [hfun]
  exact hgap

/-- Up to and including the seam, the glued base has the germ of the interior
chart, read at the frozen angle. -/
theorem graphTrialGluedBase_eventuallyEq_interior {α L K ε : ℝ} (hα : 0 < α) (hL : 0 < L)
    (hK : 0 < K) (hscale : α * L * K ≤ 1 / 2) {gb : Space → ℝ} {fb : Slow → ℝ}
    {Gc : Angles × ℝ × Space → ℝ}
    (hmatch : ∀ θ : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ ang : UnitSphere,
      gb (Real.sinh (radialXi α L κ) • (ang : Space)) +
          (α * ε / 2) * fb (θ, Real.sinh (radialXi α L κ) • (ang : Space)) =
        radialXi α L κ + α * Gc (θ, κ, (ang : Space)))
    {z : Slow} (hz : ‖z.2‖ ≤ interiorSimilarityRadius α L K) :
    graphTrialGluedBase α L K ε gb fb Gc =ᶠ[𝓝 z] fun q : Slow ↦ interiorSimilarityGraph
      (seedBallGraph α ε gb (fun w : ℝ × Space ↦ fb (q.1, w.2))) (0, q.2) := by
  let r := interiorSimilarityRadius α L K
  let κ : Slow → ℝ := fun w ↦ (nullPlaneCoords (α * L) 1 ‖w.2‖).2
  have hn : Continuous (fun w : Slow ↦ ‖w.2‖) := continuous_snd.norm
  have hκ : Continuous κ := by
    change Continuous (fun w : Slow ↦ (1 - ‖w.2‖) / (α * L * (1 + ‖w.2‖)))
    exact (continuous_const.sub hn).div (continuous_const.mul (continuous_const.add hn))
      (fun w ↦ (by positivity : 0 < α * L * (1 + ‖w.2‖)).ne')
  rcases hz.lt_or_eq with hl | he
  · filter_upwards [hn.continuousAt.eventually_lt_const hl] with w hw
    exact ite_eq_left hw.le
  · have hκz : κ z = K := by
      have hd : 0 < 1 + α * L * K := by positivity
      change (1 - ‖z.2‖) / (α * L * (1 + ‖z.2‖)) = K
      rw [he, show interiorSimilarityRadius α L K = (1 - α * L * K) / (1 + α * L * K) from rfl]
      have hh : 1 + (1 - α * L * K) / (1 + α * L * K) = 2 / (1 + α * L * K) := by
        field_simp [hd.ne']
        ring
      rw [hh]
      field_simp [hα.ne', hL.ne', hd.ne']
      ring
    have hov : κ z ∈ Ioo (K / 2) (2 * K) := by
      rw [hκz]
      exact ⟨by linarith only [hK], by linarith only [hK]⟩
    filter_upwards [hκ.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hov.1 hov.2)] with w hw
    have hm := ballGraph_eq_outerGraph_on_overlap (a := 0) hα hL hK hscale
      (f := fun v : ℝ × Space ↦ fb (w.1, v.2)) (G := fun q : ℝ × ℝ × Space ↦ Gc (w.1, q.2))
      (hmatch w.1) hw
    change (if ‖w.2‖ ≤ r then _ else _) = _
    rw [← hm, ite_self]

/-- The family `GraphJoinBaseInputs` with one margin for all `δ ∈ (0, δ₁]`. -/
theorem SeedDampingFamily.graphJoinBaseInputs {p : ℕ} {α L K ε δ₁ B c₀ C₀ A L₁ L₂ r : ℝ}
    {Ω : Angles} {g : ℝ → ℝ} {H d : ℝ → ℝ → ℝ} {fb : ℝ → Slow → ℝ}
    {Gc F : ℝ → Angles × ℝ × Space → ℝ}
    (hF : SeedDampingFamily α L K ε δ₁ B c₀ C₀ A L₁ L₂ r Ω g H d fb Gc F)
    (hαp : α = 2 / ((p : ℝ) - 1)) (hsmall : ε * B ≤ 1 / 3)
    (hbudget : α * ε * B ≤ 1)
    (houter : α * (K * C₀ ^ 2 + 4 * A ^ 2) ≤ c₀ / max 1 K)
    (hg : ContDiff ℝ ∞ g) (he : Function.Even g)
    (hGb : ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ ang : UnitSphere,
      hyperboloidReferenceHeight g (Real.sinh (radialXi α L κ) • (ang : Space)) =
        radialXi α L κ + α * seedRadialPotential α L g κ)
    (hgap : ∀ y : Space, let x := similarityToHyperboloid y
      DifferentiableAt ℝ (hyperboloidReferenceHeight g) x ∧
        1 * α ≤ 1 - ‖hyperboloidDualVector x (gradient (hyperboloidReferenceHeight g) x)‖ ^ 2) :
    ∃ η > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁, GraphJoinBaseInputs p (ε⁻¹ • Ω) L₁ L₂ δ
      (fullConeSimilarityRadius α L) η (seedDampingBase α L K ε g fb Gc δ) := by
  have hα := hF.alpha_pos
  have hL := hF.scale_pos
  have hαL := hF.alpha_mul_scale_lt_one
  have hK := hF.cut_pos
  have hscale := hF.scale_cut
  have hε := hF.eps_pos
  have hB := hF.bound_nonneg
  have hc₀ := hF.outer_lower_pos
  have hC₀ := hF.outer_upper_nonneg
  subst hαp
  have hm : 0 < c₀ / max 1 K := div_pos hc₀ (one_pos.trans_le (le_max_left _ _))
  have hS (δ : ℝ) (hδ : δ ∈ Ioc 0 δ₁) :=
    (gluedSeedData_of_correction hα hL hαL hK hscale hε hB hsmall hbudget hm houter hC₀ hg he
      hGb hgap ((hF.correction δ hδ).toGluedSeedCorrectionData hc₀.le hC₀)
      ).graphJoinBaseInputs_explicitMargin
  exact ⟨_, (hS δ₁ ⟨hF.cap_pos, le_rfl⟩).1, fun δ hδ ↦ (hS δ hδ).2⟩

/-- **`C⁴⁸` convergence of the damping family** (Corollary 6.4, the limit `δ → 0`): inside the seam
the difference of the reference profiles is `(α ε / 2) (fb δ - fb 0)` in the regular chart (`fb 0`
need not vanish); outside the seam it is the difference of the continued outer graphs. -/
theorem SeedDampingFamily.graphJoinBaseFamilyC48Limit
    {α L K ε δ₁ B c₀ C₀ A L₁ L₂ r : ℝ}
    {Ω : Angles} {g : ℝ → ℝ} {H d : ℝ → ℝ → ℝ} {fb : ℝ → Slow → ℝ}
    {Gc F : ℝ → Angles × ℝ × Space → ℝ}
    (hF : SeedDampingFamily α L K ε δ₁ B c₀ C₀ A L₁ L₂ r Ω g H d fb Gc F)
    (hg : ContDiff ℝ ∞ g) (he : Function.Even g)
    (hGb : ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ ang : UnitSphere,
      hyperboloidReferenceHeight g (Real.sinh (radialXi α L κ) • (ang : Space)) =
        radialXi α L κ + α * seedRadialPotential α L g κ)
    (hreg : ∀ δ ∈ Ioc 0 δ₁, ContDiff ℝ (48 : ℕ) (seedDampingBase α L K ε g fb Gc δ)) :
    GraphJoinBaseFamilyC48Limit (ε⁻¹ • Ω) r (seedDampingBase α L K ε g fb Gc) := by
  have hα := hF.alpha_pos
  have hL := hF.scale_pos
  have hK := hF.cut_pos
  have hscale := hF.scale_cut
  have hρ1 : interiorSimilarityRadius α L K < 1 := by
    unfold interiorSimilarityRadius
    rw [div_lt_iff₀ (by positivity)]
    linarith only [mul_pos (mul_pos hα hL) hK]
  have hm0 := hF.zero_overlap
  have hmδ (δ : ℝ) (hδ : δ ∈ Ioc 0 δ₁) :=
    graphTrialGluedBase_overlap_identity (ε := ε) hGb (hF.correction δ hδ).glue
      (hF.correction δ hδ).outer_overlap
  have hb0 : ContDiff ℝ (48 : ℕ) (seedDampingBase α L K ε g fb Gc 0) :=
    graphTrialGluedBase_contDiff hα hL hK hscale hm0
      (fun z hz ↦ seed_interior_chart_regular_of_radial_background (by simp) hα hL hK hg he hz
        (hF.zero_ball_regular z hz))
      hF.outer_zero_regular
  refine ⟨hb0, fun τ hτ ↦ ?_⟩
  obtain ⟨δo, hδo, hout⟩ := hF.outer_continuous τ hτ
  obtain ⟨C, hC, hball⟩ := hF.ball_lipschitz
  have hD : 0 < |α * ε / 2| * C + 1 := by positivity
  refine ⟨min δ₁ (min δo (τ / (|α * ε / 2| * C + 1))),
    lt_min hF.cap_pos (lt_min hδo (div_pos hτ hD)), fun δ hδ ↦ ?_⟩
  have hδ₁ : δ ∈ Ioc 0 δ₁ := ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩
  have hδo' : δ ∈ Ioc 0 δo := ⟨hδ.1, hδ.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hδτ : δ ≤ τ / (|α * ε / 2| * C + 1) :=
    hδ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨hreg δ hδ₁, fun j hj z hz ↦ ?_⟩
  have hzr : ‖z.2‖ < r := mem_ball_zero_iff.mp hz.2
  rw [iteratedFDerivWithin_of_isOpen j (isOpen_univ.prod isOpen_ball) hz]
  by_cases hin : ‖z.2‖ ≤ interiorSimilarityRadius α L K
  · have hφc : Tendsto (fun w : ST ↦ (w.1 • (ε⁻¹ • Ω), w.2)) (𝓝 z)
        (𝓝 (z.1 • (ε⁻¹ • Ω), z.2)) :=
      ((continuous_fst.smul continuous_const).prodMk continuous_snd).tendsto z
    have hI (δ' : ℝ)
        (hm : ∀ θ : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ ang : UnitSphere,
          hyperboloidReferenceHeight g (Real.sinh (radialXi α L κ) • (ang : Space)) +
              (α * ε / 2) * fb δ' (θ, Real.sinh (radialXi α L κ) • (ang : Space)) =
            radialXi α L κ + α * Gc δ' (θ, κ, (ang : Space))) :
        (fun w : ST ↦ seedDampingBase α L K ε g fb Gc δ' (w.1 • (ε⁻¹ • Ω), w.2)) =ᶠ[𝓝 z]
          fun w : ST ↦ interiorSimilarityGraph (seedBallGraph α ε (hyperboloidReferenceHeight g)
            (fun v : ℝ × Space ↦ fb δ' (w.1 • (ε⁻¹ • Ω), v.2))) (0, w.2) :=
      (graphTrialGluedBase_eventuallyEq_interior hα hL hK hscale hm
        (z := (z.1 • (ε⁻¹ • Ω), z.2)) hin).comp_tendsto hφc
    have hE : (fun w : ST ↦ seedDampingBase α L K ε g fb Gc δ (w.1 • (ε⁻¹ • Ω), w.2)) -
        (fun w : ST ↦ seedDampingBase α L K ε g fb Gc 0 (w.1 • (ε⁻¹ • Ω), w.2)) =ᶠ[𝓝 z]
        fun w : ST ↦ (α * ε / 2) • (fb δ (w.1 • (ε⁻¹ • Ω), similarityToHyperboloid w.2) -
          fb 0 (w.1 • (ε⁻¹ • Ω), similarityToHyperboloid w.2)) := by
      filter_upwards [hI δ (hmδ δ hδ₁), hI 0 hm0] with w h1 h2
      rw [Pi.sub_apply, h1, h2]
      simp only [interiorSimilarityGraph, seedBallGraph, smul_eq_mul]
      ring
    have hy1 : ‖z.2‖ < 1 := hin.trans_lt hρ1
    have hφ : ContDiffAt ℝ ((trialWaveBallOrder 2 + 3 : ℕ) : ℕ∞ω)
        (fun w : ST ↦ (w.1 • (ε⁻¹ • Ω), similarityToHyperboloid w.2)) z :=
      (contDiffAt_fst.smul contDiffAt_const).prodMk
        ((contDiffAt_similarityToHyperboloid_of_norm_lt_one hy1).comp z contDiffAt_snd)
    have hf := (hF.correction δ hδ₁).fb_regular (z.1 • (ε⁻¹ • Ω), z.2) hin
    have hf0 := hF.zero_ball_regular (z.1 • (ε⁻¹ • Ω), z.2) hin
    have hφ48 : ContDiffAt ℝ ((48 : ℕ) : ℕ∞ω)
        (fun w : ST ↦ (w.1 • (ε⁻¹ • Ω), similarityToHyperboloid w.2)) z :=
      hφ.of_le (by exact_mod_cast le_trialWaveBallOrder_two_add_three)
    have hcd : ContDiffAt ℝ j
        (fun w : ST ↦ fb δ (w.1 • (ε⁻¹ • Ω), similarityToHyperboloid w.2) -
          fb 0 (w.1 • (ε⁻¹ • Ω), similarityToHyperboloid w.2)) z :=
      ((hf.comp z hφ).of_le (by exact_mod_cast hj.trans le_trialWaveBallOrder_two_add_three)).sub
        ((hf0.comp z hφ48).of_le (by exact_mod_cast hj))
    rw [(hE.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_const_smul_apply' hcd, norm_smul,
      Real.norm_eq_abs]
    have h1 := mul_le_mul_of_nonneg_left (hball δ hδ₁ j hj z hin) (abs_nonneg (α * ε / 2))
    have h2 := (le_div_iff₀ hD).mp hδτ
    have h3 : |α * ε / 2| * (C * δ) = δ * (|α * ε / 2| * C + 1) - δ := by ring
    linarith only [h1, h2, h3, hδ.1]
  · have hn : Continuous (fun w : ST ↦ ‖w.2‖) := continuous_snd.norm
    have hEo : (fun w : ST ↦ seedDampingBase α L K ε g fb Gc δ (w.1 • (ε⁻¹ • Ω), w.2)) -
        (fun w : ST ↦ seedDampingBase α L K ε g fb Gc 0 (w.1 • (ε⁻¹ • Ω), w.2)) =ᶠ[𝓝 z]
        fun w : ST ↦
          outerSimilarityGraph α L (fun q : ℝ × ℝ × Space ↦ Gc δ (w.1 • (ε⁻¹ • Ω), q.2))
            (0, w.2) -
          outerSimilarityGraph α L (fun q : ℝ × ℝ × Space ↦ Gc 0 (w.1 • (ε⁻¹ • Ω), q.2))
            (0, w.2) := by
      filter_upwards [hn.continuousAt.eventually_const_lt (lt_of_not_ge hin)] with w hw
      have hw' : ¬ ‖w.2‖ ≤ interiorSimilarityRadius α L K := not_le.mpr hw
      simp only [Pi.sub_apply, seedDampingBase, graphTrialGluedBase, seedSimilarityGraph,
        hw', ↓reduceIte]
    rw [(hEo.iteratedFDeriv ℝ j).eq_of_nhds]
    exact hout δ hδo' j hj z (lt_of_not_ge hin) hzr

/-- **Input (A) as a damping family** (Proposition 6.1 and Corollary 6.4). A `SeedDampingFamily`
over the radial background gives both the `C⁴⁸` convergence `GraphJoinBaseFamilyC48Limit` and
`GraphJoinBaseInputs` for all `δ ∈ (0, δ₁]` with common periods, rate, radius and margin. -/
theorem SeedDampingFamily.familyInputs {p : ℕ} {α L K ε δ₁ B c₀ C₀ A L₁ L₂ r : ℝ}
    {Ω : Angles} {g : ℝ → ℝ} {H d : ℝ → ℝ → ℝ} {fb : ℝ → Slow → ℝ}
    {Gc F : ℝ → Angles × ℝ × Space → ℝ}
    (hF : SeedDampingFamily α L K ε δ₁ B c₀ C₀ A L₁ L₂ r Ω g H d fb Gc F)
    (hαp : α = 2 / ((p : ℝ) - 1)) (hsmall : ε * B ≤ 1 / 3)
    (hbudget : α * ε * B ≤ 1)
    (houter : α * (K * C₀ ^ 2 + 4 * A ^ 2) ≤ c₀ / max 1 K)
    (hg : ContDiff ℝ ∞ g) (he : Function.Even g)
    (hGb : ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ ang : UnitSphere,
      hyperboloidReferenceHeight g (Real.sinh (radialXi α L κ) • (ang : Space)) =
        radialXi α L κ + α * seedRadialPotential α L g κ)
    (hgap : ∀ y : Space, let x := similarityToHyperboloid y
      DifferentiableAt ℝ (hyperboloidReferenceHeight g) x ∧
        1 * α ≤ 1 - ‖hyperboloidDualVector x (gradient (hyperboloidReferenceHeight g) x)‖ ^ 2) :
    GraphJoinBaseFamilyC48Limit (ε⁻¹ • Ω) r (seedDampingBase α L K ε g fb Gc) ∧
      ∃ η > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁, GraphJoinBaseInputs p (ε⁻¹ • Ω) L₁ L₂ δ
        (fullConeSimilarityRadius α L) η (seedDampingBase α L K ε g fb Gc δ) := by
  obtain ⟨η, hη, hin⟩ := hF.graphJoinBaseInputs hαp hsmall hbudget houter hg he hGb hgap
  refine ⟨hF.graphJoinBaseFamilyC48Limit hg he hGb (fun δ hδ ↦ ?_), η, hη, hin⟩
  obtain ⟨-, -, -, -, -, hb, -⟩ := hin δ hδ
  exact hb.of_le (by exact_mod_cast le_trialWaveBallOrder_two_add_three)

/-- **Input (A) as a damping family, for all small `ε`** (Section 3.2, Proposition 6.1 and Corollary
6.4). For any fixed exponent threshold `N`, for all small `ε` there is an odd exponent `p` with `N ≤
p` (the statement has no further rounding condition on `p`), the radial background exists, and every
`SeedDampingFamily` over it, with convergence radius `conditionalBlowupRadius R` for the full-cone
radius `R = fullConeSimilarityRadius α L`, gives `1 < R`, the hypothesis `hlim` and the base part `∃
δ₁ > 0, ∀ δ ∈ (0, δ₁], GraphJoinBaseInputs p rate L₁ L₂ δ R η (base δ)` of `hsmall` of
`exists_finite_time_blowup_of_plateau_limit_measures_family`, with `rate = ε⁻¹ • Ω` and `base =
seedDampingBase …`. -/
theorem eventually_seedDampingFamily_inputs {ℓ B c₀ C₀ A : ℝ} {N : ℕ} (hN : 0 < N)
    (hℓ : 0 < ℓ) (hB : 0 ≤ B) (hc₀ : 0 < c₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∃ p : ℕ, Odd p ∧ N ≤ p ∧ ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ Function.Even g ∧
        ∀ (δ₁ L₁ L₂ : ℝ) (Ω : Angles) (H d : ℝ → ℝ → ℝ) (fb : ℝ → Slow → ℝ)
          (Gc F : ℝ → Angles × ℝ × Space → ℝ),
          SeedDampingFamily (2 / ((p : ℝ) - 1)) (ε ^ 2 * ℓ) (radialCut ε) ε δ₁ B c₀ C₀ A
            L₁ L₂ (conditionalBlowupRadius
              (fullConeSimilarityRadius (2 / ((p : ℝ) - 1)) (ε ^ 2 * ℓ))) Ω g H d fb Gc F →
          1 < fullConeSimilarityRadius (2 / ((p : ℝ) - 1)) (ε ^ 2 * ℓ) ∧
          GraphJoinBaseFamilyC48Limit (ε⁻¹ • Ω) (conditionalBlowupRadius
              (fullConeSimilarityRadius (2 / ((p : ℝ) - 1)) (ε ^ 2 * ℓ)))
              (seedDampingBase (2 / ((p : ℝ) - 1)) (ε ^ 2 * ℓ) (radialCut ε) ε g fb Gc) ∧
            ∃ η > (0 : ℝ), ∃ δ₂ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₂,
              GraphJoinBaseInputs p (ε⁻¹ • Ω) L₁ L₂ δ
              (fullConeSimilarityRadius (2 / ((p : ℝ) - 1)) (ε ^ 2 * ℓ)) η
              (seedDampingBase (2 / ((p : ℝ) - 1)) (ε ^ 2 * ℓ) (radialCut ε) ε g fb Gc δ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hp0 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 2 / (N : ℝ) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (div_pos two_pos hN'))
  filter_upwards [eventually_exists_graphTrialSeedBackground (m := 1) (M := 0) (A := 0)
      hℓ hB one_pos, eventually_rounded_radial_scale_le_pow hℓ 2,
    tendsto_radialCut_atTop.eventually_ge_atTop 1,
    (tendsto_orderedInputs_outerReserve C₀ A).eventually (Iio_mem_nhds hc₀), hp0]
    with ε hbg hpow hK1 hres hεp
  obtain ⟨p, hodd, hp5, hround, hε, hα, -, hαε, hL, hK, hαL, hscale, hsmall, hbudget, -,
    v, g, hv, hvo, hode, -, hg, hge, hgv, -, -, -, hGb, hgap, -⟩ := hbg
  have hp5' : (5 : ℝ) < p := by exact_mod_cast hp5
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith only [hp5']
  have hround' : |1 / (2 / ((p : ℝ) - 1)) - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 := by
    rw [one_div_div]
    obtain ⟨h1, h2⟩ := abs_le.mp hround
    rw [abs_le]
    constructor <;> linarith only [h1, h2]
  have hα2 := hpow _ hα hround'
  have hlt : (2 : ℝ) / ((p : ℝ) - 1) < 2 / (N : ℝ) := hαε.trans_lt hεp
  have hlt' := (div_lt_div_iff_of_pos_left two_pos hp1 hN').mp hlt
  have hle : (N : ℝ) ≤ p := by linarith only [hlt']
  have houter : 2 / ((p : ℝ) - 1) * (radialCut ε * C₀ ^ 2 + 4 * A ^ 2) ≤
      c₀ / max 1 (radialCut ε) := by
    rw [max_eq_right hK1, le_div_iff₀ hK]
    have hnn : 0 ≤ (radialCut ε * C₀ ^ 2 + 4 * A ^ 2) * radialCut ε := by positivity
    have hres' : (ε * radialCut ε) ^ 2 * C₀ ^ 2 + ε * (ε * radialCut ε) * (4 * A ^ 2) < c₀ :=
      hres
    calc 2 / ((p : ℝ) - 1) * (radialCut ε * C₀ ^ 2 + 4 * A ^ 2) * radialCut ε
        = 2 / ((p : ℝ) - 1) * ((radialCut ε * C₀ ^ 2 + 4 * A ^ 2) * radialCut ε) := by ring
      _ ≤ ε ^ 2 * ((radialCut ε * C₀ ^ 2 + 4 * A ^ 2) * radialCut ε) :=
        mul_le_mul_of_nonneg_right hα2 hnn
      _ = (ε * radialCut ε) ^ 2 * C₀ ^ 2 + ε * (ε * radialCut ε) * (4 * A ^ 2) := by ring
      _ ≤ c₀ := hres'.le
  refine ⟨p, hodd, by exact_mod_cast hle, g, hg, hge, ?_⟩
  intro δ₁ L₁ L₂ Ω H d fb Gc F hF
  obtain ⟨hlim, η, hη, hin⟩ := hF.familyInputs rfl hsmall hbudget houter hg hge hGb hgap
  exact ⟨one_lt_fullConeSimilarityRadius hα hL hαL, hlim, η, hη, δ₁, hF.cap_pos, hin⟩

end NLW

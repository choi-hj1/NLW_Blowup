module

public import NLW.Acoustic.FinalAssemblySequences
public import NLW.Acoustic.FinalAssemblyFamily
import NLW.Acoustic.VanishCloseRayGeomPaths
import NLW.Acoustic.GraphFullConeMargin
import all NLW.Acoustic.ConditionalFiniteTimeBlowup
import NLW.Scalar.RoundedExponentPowerBounds
import NLW.Radial.ScaleLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The path geometry for the base family, for Input 4 of `GraphJoinFourInputs`

Theorem 2 and Proposition 7.1. The seed data `RayGeomSeed` for the base family consist of facts on
the radial background and of the matching identity, which hold for the family, and of three
hypotheses: the jets of the ball field, the bounds `RayPhaseBounds` of the outer profile, and the
separation of the packets. They give the path geometry for the symbols of every realized trial.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Seed" => Angles × ℝ × Space
local notation "Wave" => (Angles × ℝ) × Space

/-- Proposition 6.1 and Theorem 2: the hypotheses on a ball field `fb` and an outer profile `Gc`
which give the path geometry needed for Input 4 of `GraphJoinFourInputs`. The ball field has jets of
order at most two of size `ε ^ n` in the hyperbolic charts for `κ ≥ 3K/4`; the profile satisfies
(2.7), (2.8), (2.9) with the numerical constant `C`, (2.10) with the constant `c`, and (2.11) with
some function `Z_*`; and the centers of the packets are separated by `d`. -/
structure FinalAssemblyPhase {ι : Type*} (n : ℕ) (α L K ε Λ d C c C₁ ηs : ℝ) (rate : Angles)
    (center : ι → Metric.sphere (0 : Space) (nullSphereRadius (α * L))) (fb : Slow → ℝ)
    (Gc : Seed → ℝ) : Prop where
  ball : ∀ θ : Angles, ∀ y : Space, ‖y‖ ≤ interiorSimilarityRadius α L (3 * K / 4) →
    let F := seedBallChart fb θ (similarityToHyperboloid y)
    |fb (θ, similarityToHyperboloid y)| ≤ ε ^ n ∧
      ContDiffAt ℝ 2 fb (θ, similarityToHyperboloid y) ∧ ‖fderiv ℝ F 0‖ ≤ ε ^ n ∧
        ‖fderiv ℝ (fderiv ℝ F) 0‖ ≤ ε ^ n
  phase : RayPhaseBounds (nullSphereRadius (α * L)) K ε Λ d C c rate center Gc
  primitive : ∃ Zs : Seed → ℝ,
    RayPhasePrimitive (nullSphereRadius (α * L)) K ε ηs C C₁ 1 1 rate Gc Zs
  separated : ∀ ⦃i j⦄, i ≠ j →
    d ≤ nullSphereRadius (α * L) * packetRoundAngle (center i) (center j)

/-- The seed data of the path geometry from the radial background, the matching identity
and the hypotheses on the phase. -/
theorem FinalAssemblyPhase.rayGeomSeed {ι : Type*} {n : ℕ} {α L K ε Λ d C c C₁ ηs : ℝ} {rate : Angles}
    {center : ι → Metric.sphere (0 : Space) (nullSphereRadius (α * L))} {fb : Slow → ℝ}
    {Gc : Seed → ℝ} {g : ℝ → ℝ} (h : FinalAssemblyPhase n α L K ε Λ d C c C₁ ηs rate center fb Gc)
    (hg : FinalAssemblyRadial α L K g)
    (hmatch : ∀ θ : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ y : UnitSphere,
      hyperboloidReferenceHeight g (Real.sinh (radialXi α L κ) • (y : Space)) +
          (α * ε / 2) * fb (θ, Real.sinh (radialXi α L κ) • (y : Space)) =
        radialXi α L κ + α * Gc (θ, κ, (y : Space))) :
    RayGeomSeed n α L K ε Λ d C c rate center g fb Gc :=
  { smooth := hg.smooth
    even := hg.even
    ode := hg.ode
    slope_zero := hg.slope_zero
    range := hg.range
    potential := hg.potential
    matching := hmatch
    ball := h.ball
    phase := h.phase
    separated := h.separated }

/-- The closed balls of the tests lie in the region `κ ≥ -1/8`. -/
theorem finalAssembly_wall {α L : ℝ} (hα : 0 < α) (hL : 0 < L) (hαL : α * L ≤ 1 / 4) {o : ℝ}
    (ho : o ≤ 1 + 15 * (conditionalBlowupRadius (fullConeSimilarityRadius α L) - 1) / 16) {y : Space}
    (hy : y ∈ closedBall (0 : Space) o) : -(1 / 8) ≤ rayGeomKappa α L y := by
  have hl := mul_pos hα hL
  have hn : ‖y‖ ≤ o := mem_closedBall_zero_iff.mp hy
  have h₁ : 0 < 1 - α * L / 4 := by linarith only [hαL]
  have hR : fullConeSimilarityRadius α L - 1 = (α * L / 2) / (1 - α * L / 4) := by
    rw [fullConeSimilarityRadius, div_sub_one h₁.ne']
    congr 1
    ring
  have h₂ : (α * L / 2) / (1 - α * L / 4) ≤ 8 / 15 * (α * L) := by
    rw [div_le_iff₀ h₁]
    have := mul_le_mul_of_nonneg_left hαL hl.le
    linarith only [this]
  have h₃ : conditionalBlowupRadius (fullConeSimilarityRadius α L) - 1 =
      (fullConeSimilarityRadius α L - 1) / 2 := by
    unfold conditionalBlowupRadius
    ring
  rw [h₃, hR] at ho
  rw [rayGeomKappa_eq, le_div_iff₀ (by positivity)]
  have h₄ : ‖y‖ - 1 ≤ α * L / 4 := by linarith only [hn, ho, h₂]
  have h₅ := mul_nonneg hl.le (norm_nonneg y)
  rcases le_or_gt ‖y‖ 1 with h | h
  · linarith only [h, h₅, hl]
  · have h₆ := mul_le_mul_of_nonneg_left h.le hl.le
    linarith only [h₄, h₆]

/-- Proposition 7.1, for the base family. The number `η₀` depends on the numerical constants `C`,
`C₀`, `M`, `Cβ`; then the separation `d`, the threshold for the width scale `Λ`, the constants `c`,
`C₁`, `ηs ≤ η₀`, the bound `ϖ` of the frequencies and `ℓ` are chosen; then `ε` is small and `p` is a
rounded odd exponent. For every normalized radial background, every ball field and outer profile
with the matching identity and the hypotheses `FinalAssemblyPhase`, and every damping `0 ≤ δ ≤ 1`,
the glued base with the base inputs has the path geometry needed for Input 4 of
`GraphJoinFourInputs`, for all realized trial data. -/
theorem exists_eventually_finalAssembly_geometry {n : ℕ} (hn : 3 ≤ n) {C C₀ M Cβ : ℝ} (hC : 1 ≤ C)
    (hC₀ : 0 ≤ C₀) (hM : 0 < M) (hCβ : 0 ≤ Cβ) :
    ∃ η₀ > 0, ∀ d : ℝ, 0 < d → ∃ Λ₀ : ℝ, 1 ≤ Λ₀ ∧ ∀ Λ : ℝ, Λ₀ ≤ Λ → ∀ c : ℝ, 0 < c →
      ∀ C₁ : ℝ, 0 ≤ C₁ → ∀ ηs : ℝ, 0 ≤ ηs → ηs ≤ η₀ → ∀ ϖ ℓ : ℝ, 0 ≤ ϖ → 0 < ℓ →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
        let α : ℝ := 2 / ((p : ℝ) - 1)
        let L := ε ^ 2 * ℓ
        let K := radialCut ε
        ∀ Ω : Angles, ‖Ω‖ ≤ ϖ → Ω.1 ≠ 0 → ∀ {ι : Type*}
          {center : ι → Metric.sphere (0 : Space) (nullSphereRadius (α * L))}
          {g : ℝ → ℝ} {fb : ℝ → Slow → ℝ} {Gc : ℝ → Seed → ℝ} {δ εb : ℝ},
          FinalAssemblyRadial α L K g →
          FinalAssemblyPhase n α L K ε Λ d C c C₁ ηs (ε⁻¹ • Ω) center (fb δ) (Gc δ) →
          (∀ θ : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ y : UnitSphere,
            hyperboloidReferenceHeight g (Real.sinh (radialXi α L κ) • (y : Space)) +
                (α * ε / 2) * fb δ (θ, Real.sinh (radialXi α L κ) • (y : Space)) =
              radialXi α L κ + α * Gc δ (θ, κ, (y : Space))) →
          0 ≤ δ → δ ≤ 1 → ∀ (hR : 1 < fullConeSimilarityRadius α L)
          (hbase : GraphJoinBaseInputs p (ε⁻¹ • Ω) 1 1 δ (fullConeSimilarityRadius α L) εb
            (seedDampingBase α L K ε g fb Gc δ)),
          ∀ (o q : ℝ) (hq : 0 < q) (hqr : q < conditionalBlowupRadius (fullConeSimilarityRadius α L)),
          0 < o → o < q → 1 ≤ q →
          q ≤ 1 + 15 * (conditionalBlowupRadius (fullConeSimilarityRadius α L) - 1) / 16 →
          ∀ (M' : ℝ) (P v : ℝ → ℝ) (corr : ℕ → Slow → ℝ) (wave : ℕ → Wave → ℝ) (t₀ h₀ b μ : ℝ)
            (hData : GraphJoinRealizedTrialData p (ε⁻¹ • Ω) conditionalBlowupSlowEquiv
              conditionalBlowupWaveEquiv (seedDampingBase α L K ε g fb Gc δ) 1 1 δ 0
              (conditionalBlowupRadius (fullConeSimilarityRadius α L)) (fullConeSimilarityRadius α L)
              εb (1 / 2) M' P v corr wave t₀ h₀ b μ),
            VanishCloseAssembleGeometry (outer := o) M C₀ Cβ p
              (graphJoinTrialSymbols hq hqr (conditionalBlowupRadius_lt hR).le hbase hData (o + 1)) δ := by
  obtain ⟨η₀, hη₀, h⟩ :=
    exists_eventually_glued_assembleGeometry conditionalBlowupSlowEquiv hn hC hC₀ hM hCβ
  refine ⟨η₀, hη₀, fun d hd ↦ ?_⟩
  obtain ⟨Λ₀, hΛ₀, h⟩ := h d hd
  refine ⟨Λ₀, hΛ₀, fun Λ hΛ c hc C₁ hC₁ ηs hηs hηs₀ ϖ ℓ hϖ hℓ ↦ ?_⟩
  have hlim : Tendsto (fun ε : ℝ ↦ ε ^ 2 * ℓ) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ ↦ ε ^ 2 * ℓ) (𝓝 0) (𝓝 (0 ^ 2 * ℓ)) :=
      ((continuous_pow 2).mul continuous_const).tendsto 0
    rw [zero_pow two_ne_zero, zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  filter_upwards [h Λ hΛ c hc C₁ hC₁ ηs hηs hηs₀ ϖ ℓ hϖ hℓ, self_mem_nhdsWithin,
    eventually_roundedOddExponent_le_pow_div_hundred hℓ 0, finalAssembly_eventually_exists_odd hℓ 0,
    hlim.eventually (Iic_mem_nhds one_pos)] with ε h hε hsmall hexp hL₁
  intro p hp hround α L K Ω hΩ hΩ₁ ι center g fb Gc δ εb hg hphase hmatch hδ hδ₁ hR hbase o q hq hqr ho
    hoq hq₁ hq₂ M' P v corr wave t₀ h₀ b μ hData
  have hε : 0 < ε := hε
  have hL₁ : ε ^ 2 * ℓ ≤ 1 := hL₁
  have hp5 : (5 : ℝ) < p := by exact_mod_cast (hexp.2 p hp hround).1
  have hα : 0 < α := div_pos two_pos (by linarith only [hp5])
  have hα₁ : α ≤ 1 / 100 := by simpa only [pow_zero] using hsmall p hp hround
  have hL : 0 < L := mul_pos (pow_pos hε 2) hℓ
  have hαL : α * L ≤ 1 / 4 :=
    (mul_le_of_le_one_right hα.le hL₁).trans (hα₁.trans (by norm_num))
  obtain ⟨Zs, hZ⟩ := hphase.primitive
  have hqR : q ≤ fullConeSimilarityRadius α L := (hqr.trans (conditionalBlowupRadius_lt hR)).le
  have hεb : 0 < εb := hbase.2.2.2.2.1
  refine h p hp hround Ω hΩ hΩ₁ δ (margin := (εb / 2) ^ 2) (η := εb) (w₀ := 1 / 2) hq hqr hbase.1.ne'
    hbase.2.1.ne' (pow_pos (half_pos hεb) 2) hεb
    (pow_le_pow_left₀ (half_pos hεb).le (half_le_self hεb.le) 2) one_half_pos
    (fun i hi ↦ (hData.contDiff_coefficient i hi).of_le (by norm_num))
    (hData.coefficient_periodic (mem_insert _ _))
    (hData.coefficient_periodic (mem_insert_of_mem _ rfl))
    (hbase.extension_geometry hData.extension_eqOn (conditionalBlowupRadius_lt hR).le) o
    (hphase.rayGeomSeed hg hmatch)
    (fun θ y hy ↦ ?_) hg.normalized hZ ho hoq hq₁ hqR
    (fun y hy ↦ finalAssembly_wall hα hL hαL (hoq.le.trans hq₂) hy) hδ hδ₁
  exact hData.extension_eqOn (show (θ, y) ∈ trialBallDomain Angles _ from ⟨mem_univ _, hy⟩)

end NLW

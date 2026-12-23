module

public import NLW.Acoustic.VanishCloseRayGeomFaces
public import NLW.Acoustic.VanishCloseRayGeomHigh
public import NLW.Acoustic.VanishCloseRayGeomLow
public import NLW.Acoustic.VanishCloseAssembleFaceCore

import NLW.Acoustic.VanishCloseRayGeomExtend
import NLW.Acoustic.VanishCloseRayGeomNullGrowth
import NLW.Scalar.RoundedExponentPowerBounds
import all NLW.Acoustic.OddExponentParameter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # All path geometry for the glued seed

Proposition 7.1 with Lemmas 7.3 and 7.5: the predicate `VanishCloseAssembleGeometry` of the face
data, for the frozen symbols of the glued seed. It contains class (i) over boxes of ratio at most
`M`, the variant of class (i) with unbounded magnitudes and a fixed sign above `M`, the growth along
null lines (7.5), and class (ii) for all top magnitudes `N ≤ 2`.

The numbers `M`, `C₀`, `Cβ` are numerical and come first; the constants of the angular construction, the
number `η_*`, the scale `ℓ`, `ε`, the odd exponent, the seed and the damping follow in this order.

* `exists_eventually_glued_assembleGeometry`: the theorem.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Seed" => Angles × ℝ × Space

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- **Proposition 7.1 for the glued seed**, in the form used by the face data. The hypotheses on the
phase are `RayGeomSeed` (the radial background, Proposition 6.1 in the ball, and Theorem 2), the
normalization of the background at `κ = 1` (`hnorm`) and `RayPhasePrimitive`, see (2.11). The base
equals the glued base over the closed ball `κ ≥ -1/4` only, as for the extended base of the
approximate wave. The closed ball of the tests lies in `κ ≥ -1/8`, the first frequency is not zero,
and `0 ≤ δ ≤ 1`. -/
theorem exists_eventually_glued_assembleGeometry (eG : E ≃L[ℝ] (ℝ × ℝ) × Space) {n : ℕ}
    (hn : 3 ≤ n) {C C₀ M Cβ : ℝ} (hC : 1 ≤ C) (hC₀ : 0 ≤ C₀) (hM : 0 < M) (hCβ : 0 ≤ Cβ) :
    ∃ η₀ > 0, ∀ d : ℝ, 0 < d → ∃ Λ₀ : ℝ, 1 ≤ Λ₀ ∧ ∀ Λ : ℝ, Λ₀ ≤ Λ → ∀ c : ℝ, 0 < c →
      ∀ C₁ : ℝ, 0 ≤ C₁ → ∀ ηs : ℝ, 0 ≤ ηs → ηs ≤ η₀ → ∀ ϖ ℓ : ℝ, 0 ≤ ϖ → 0 < ℓ →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
        let α : ℝ := 2 / ((p : ℝ) - 1)
        let L := ε ^ 2 * ℓ
        let K := radialCut ε
        ∀ Ω : Angles, ‖Ω‖ ≤ ϖ → Ω.1 ≠ 0 → let rate := ε⁻¹ • Ω
        ∀ {L₁ L₂ : ℝ} (δ : ℝ) {margin q r : ℝ} {base : E → ℝ} {corr : ℕ → E → ℝ} (hq : 0 < q)
          (hqr : q < r) (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) {η w₀ : ℝ} (hmar : 0 < margin) (hη : 0 < η)
          (hmη : margin ≤ η ^ 2) (hw₀ : 0 < w₀)
          (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199),
            ContDiff ℝ (2 + 1 : ℕ) (trialGraphCoefficient base corr i))
          (h₁ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
            Periodic (trialGraphCoefficient base corr i) (eG.symm ((L₁, 0), 0)))
          (h₂ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
            Periodic (trialGraphCoefficient base corr i) (eG.symm ((0, L₂), 0)))
          (hgeom : ∀ θ y, y ∈ ball (0 : Space) r →
            (let g := gradient (fun x ↦ (base ∘ eG.symm) (θ, x)) y
             ‖g‖ + η ≤ 1 - ⟪g, y⟫_ℝ) ∧
            w₀ ≤ phaseGraphSlope 1 (graphTrialBallSlowSlice rate θ (base ∘ eG.symm)) (0, y))
          (outer : ℝ) {ι : Type*}
          {center : ι → Metric.sphere (0 : Space) (nullSphereRadius (α * L))}
          {g : ℝ → ℝ} {fb : Angles × Space → ℝ} {Gc Zs : Seed → ℝ},
          RayGeomSeed n α L K ε Λ d C c rate center g fb Gc →
          (∀ θ : Angles, ∀ y ∈ closedBall (0 : Space) (fullConeSimilarityRadius α L),
            (base ∘ eG.symm) (θ, y) =
              graphTrialGluedBase α L K ε (hyperboloidReferenceHeight g) fb Gc (θ, y)) →
          g (radialXi α L 1) = radialXi α L 1 →
          RayPhasePrimitive (nullSphereRadius (α * L)) K ε ηs C C₁ L₁ L₂ rate Gc Zs →
          0 < outer → outer < q → 1 ≤ q → q ≤ fullConeSimilarityRadius α L →
          (∀ y ∈ closedBall (0 : Space) outer, -(1 / 8) ≤ rayGeomKappa α L y) → 0 ≤ δ → δ ≤ 1 →
          VanishCloseAssembleGeometry (outer := outer) M C₀ Cβ p
            (graphJoinFrozenSymbols eG rate δ hq hqr hL₁ hL₂ hmar hη.le hmη hw₀ hf h₁ h₂ hgeom
              (outer + 1)) δ := by
  let n₀ := 1 / (20 * (1 + C₀))
  have hn₀ : 0 < n₀ := by positivity
  have hn₁ : 20 * (1 + C₀) * n₀ ≤ 1 := by
    dsimp only [n₀]
    exact (mul_one_div_cancel (by positivity)).le
  obtain ⟨c₄, -, hfaces⟩ := exists_eventually_glued_ray_geometry (M := M) (N₀ := 2) (n₀ := n₀) eG hn hC
    hC₀ hM two_pos hCβ hn₀ hn₁
  have hhigh := exists_eventually_glued_high_geometry eG hn hC zero_le_one hM
  obtain ⟨η₀, hη₀, hlow⟩ := exists_eventually_glued_low_geometry (N₀ := 2) eG hn hC hC₀ two_pos hCβ
  refine ⟨η₀, hη₀, fun d hd ↦ ?_⟩
  obtain ⟨Λ₁, hΛ₁, hfaces⟩ := hfaces d hd
  obtain ⟨Λ₂, -, hhigh⟩ := hhigh d hd
  obtain ⟨Λ₃, -, hlow⟩ := hlow d hd
  refine ⟨max Λ₁ (max Λ₂ Λ₃), hΛ₁.trans (le_max_left _ _),
    fun Λ hΛ c hc C₁ hC₁ ηs hηs hηs₀ ϖ ℓ hϖ hℓ ↦ ?_⟩
  have l₂ : Λ₂ ≤ Λ := (le_max_left _ _).trans ((le_max_right _ _).trans hΛ)
  have l₃ : Λ₃ ≤ Λ := (le_max_right _ _).trans ((le_max_right _ _).trans hΛ)
  filter_upwards [hfaces Λ ((le_max_left _ _).trans hΛ) c hc ϖ ℓ hϖ hℓ, hhigh Λ l₂ c hc ϖ ℓ hϖ hℓ,
    hlow Λ l₃ c hc C₁ hC₁ ηs hηs hηs₀ ϖ ℓ hϖ hℓ, eventually_mem_nhdsWithin,
    eventually_roundedOddExponent_le_pow_div_hundred hℓ 22, eventually_three_lt_radial_scale hℓ,
    eventually_rayGeom_slope_budgets hC hC₀ (hΛ₁.trans ((le_max_left _ _).trans hΛ)) hc hℓ,
    tendsto_radialCut_atTop.eventually_ge_atTop 2]
    with ε hfaces hhigh hlow hε hpow hlarge hrange hK₂
  have hε₀ : (0 : ℝ) < ε := hε
  intro p hodd hround α L K Ω hΩ hΩ₁ rate L₁ L₂ δ margin q r base corr hq hqr hL₁ hL₂ η w₀ hmar hη hmη
    hw₀ hf h₁ h₂ hgeom outer ι center g fb Gc Zs hs hbase hnorm hZ hR hRq hq₁ hcone hwall hδ hδ₁
  have hp₁ : (0 : ℝ) < (p : ℝ) - 1 := by
    have h := hround
    unfold oddExponentParameter at h
    linarith only [(abs_le.mp h).1, hlarge]
  have hα : 0 < α := div_pos two_pos hp₁
  have hα22 : α ≤ ε ^ 22 :=
    (hpow p hodd hround).trans (div_le_self (by positivity) (by norm_num))
  obtain ⟨hr, -, -⟩ := hrange α hα hα22
  have hb₀ : ContDiff ℝ (2 + 1 : ℕ) base := hf 0 (Finset.mem_insert_self _ _)
  have hbs : ContDiff ℝ 2 (base ∘ eG.symm) :=
    (hb₀.of_le (by norm_num)).comp eG.symm.contDiff
  have hglue := rayGeomExtendProfile_glued hα hr.L_pos hr.αL_lt (two_pos.trans_le hK₂) hbase
  have hs' := hs.extend hα hr.L_pos hr.αL_lt hK₂ hbase hbs
  have hZ' := hZ.extend hα hr.L_pos hr.αL_lt (one_le_two.trans hK₂) hbase hbs hs.phase.regular
  have hδ' : |δ| ≤ 1 := abs_le.mpr ⟨by linarith only [hδ], hδ₁⟩
  exact
    { rate_ne_zero := by
        change 2 * Real.pi * (ε⁻¹ * Ω.1) / L₁ ≠ 0
        have := Real.pi_ne_zero
        have := hε₀.ne'
        positivity
      paths := fun lo hi hlo _ hhi ↦ ((hfaces p hodd hround Ω hΩ δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf
        h₁ h₂ hgeom outer hs' hglue hR.le hRq hq₁ hcone hδ').1 lo hi hlo hhi).2
      high_paths := hhigh p hodd hround Ω hΩ δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂ hgeom outer hs'
        hglue hnorm hR.le hRq hq₁ hcone hwall hδ hδ₁
      null_growth := graphJoinFrozenSymbols_nullLineGrowth eG rate δ hq hqr hL₁ hL₂ hmar hη.le hmη hw₀
        hf h₁ h₂ hgeom hη hRq
      class_two := fun N hN c' _ ↦ hlow p hodd hround Ω hΩ δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂
        hgeom outer hs' hglue hZ' hR hRq hq₁ hcone hδ' c' N hN }

end NLW

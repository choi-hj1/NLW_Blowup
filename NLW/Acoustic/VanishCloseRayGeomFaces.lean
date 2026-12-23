module

public import NLW.Acoustic.VanishCloseRayGeomAssembly
public import NLW.Acoustic.VanishCloseRayGeomConfined
public import NLW.Acoustic.OddExponentParameter
public import NLW.Oscillator.Energy

import NLW.Acoustic.VanishCloseSlopeFields
import NLW.Scalar.RoundedExponentPowerBounds
import all NLW.Acoustic.OddExponentParameter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Geometry of the controlled rays of the glued seed

Proposition 7.1 with Lemma 7.5. For the frozen symbols of the glued seed, the fields `paths` and
`confined` of the face data for the proof of Proposition 8.1, with numerical constants `M` and `C₀`.

The order of the constants is: `C`, `C₀`, `M`, `N₀`, `Cβ`, `n₀`; the separation `d`, the width `Λ`
and the sign constant `c` of the angular construction; the bound `ϖ` of the frequencies and the
scale `ℓ`, which depend on this construction; then `ε`; then the odd exponent within one of
`oddExponentParameter ℓ ε`; then the seed; then the damping `δ`.

* `exists_eventually_glued_ray_geometry`: the theorem. The input on the phase is `RayGeomSeed`: the
  radial background, Proposition 6.1 in the ball up to `κ = 3 K / 4`, and Theorem 2.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayT" => TorusRayPhase Space
local notation "Angles" => ℝ × ℝ
local notation "Seed" => Angles × ℝ × Space

/-- `√(1 + 2 α)` is within `α` of one. -/
private theorem abs_sqrt_one_add_sub_one_le {α : ℝ} (hα : 0 ≤ α) : |√(1 + 2 * α) - 1| ≤ α := by
  have h₁ : 1 ≤ √(1 + 2 * α) := Real.one_le_sqrt.mpr (by linarith only [hα])
  have e : (1 + α) ^ 2 = 1 + 2 * α + α ^ 2 := by ring
  have h₂ : √(1 + 2 * α) ≤ 1 + α := Real.sqrt_le_iff.mpr
    ⟨by linarith only [hα], by linarith only [sq_nonneg α, e]⟩
  rw [abs_of_nonneg (by linarith only [h₁])]
  linarith only [h₂]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- **Proposition 7.1 and Lemma 7.5 for the glued seed.** For every measurable control bounded by
`C₀` and every box of magnitudes with ratio at most `M`, the fields of `VanishClosePathEstimates`
hold; hence complete paths over the box have the geometry of class (i). Complete class (ii) paths
with magnitudes at most `N ≤ N₀` stay in the set of states whose outer cosine is larger than `1/8`
where `κ ≤ 2`.

The hypotheses on the phase are those of `RayGeomSeed`, with constants `C` and accuracy `ε ^ n`,
`n ≥ 3`. The regularity, the periods, the gap and the slope of the base are those which define the
frozen symbols. The bound `N ≤ N₀` is not part of the face data. -/
theorem exists_eventually_glued_ray_geometry (eG : E ≃L[ℝ] (ℝ × ℝ) × Space) {n : ℕ} (hn : 3 ≤ n)
    {C C₀ M N₀ Cβ n₀ : ℝ} (hC : 1 ≤ C) (hC₀ : 0 ≤ C₀) (hM : 0 < M) (hN₀ : 0 < N₀)
    (hCβ : 0 ≤ Cβ) (hn₀ : 0 < n₀) (hn₁ : 20 * (1 + C₀) * n₀ ≤ 1) :
    ∃ c₄ > 0, ∀ d : ℝ, 0 < d → ∃ Λ₀ : ℝ, 1 ≤ Λ₀ ∧ ∀ Λ : ℝ, Λ₀ ≤ Λ → ∀ c : ℝ, 0 < c →
      ∀ ϖ ℓ : ℝ, 0 ≤ ϖ → 0 < ℓ → ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
        let α : ℝ := 2 / ((p : ℝ) - 1)
        let L := ε ^ 2 * ℓ
        let K := radialCut ε
        ∀ Ω : Angles, ‖Ω‖ ≤ ϖ → let rate := ε⁻¹ • Ω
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
          (R : ℝ) {ι : Type*} {center : ι → Metric.sphere (0 : Space) (nullSphereRadius (α * L))}
          {g : ℝ → ℝ} {fb : Angles × Space → ℝ} {Gc : Seed → ℝ},
          RayGeomSeed n α L K ε Λ d C c rate center g fb Gc →
          base ∘ eG.symm = graphTrialGluedBase α L K ε (hyperboloidReferenceHeight g) fb Gc →
          0 ≤ R → R < q → 1 ≤ q → q ≤ fullConeSimilarityRadius α L → |δ| ≤ 1 →
          let Ls := graphJoinFrozenSymbols eG rate δ hq hqr hL₁ hL₂ hmar hη.le hmη hw₀ hf h₁ h₂
            hgeom R
          let f := pathFrozenPhase eG L₁ L₂ base corr
          (∀ lo hi : ℝ, 0 < lo → hi ≤ M * lo →
            (∃ ξ₀, Nonempty (VanishClosePathEstimates Ls δ C₀ lo hi f (deriv g)
              (Ls.pathCosine pathCoreCoordinate) (Ls.pathCosine (pathOuterCoordinate f))
              (rayGeomPacket α L) α (interiorSimilarityRadius α L K)
              (interiorSimilarityRadius α L (3 * K / 4)) c₄ ξ₀ n₀)) ∧
            vanishCloseControlledBoxGeometry Ls δ C₀ lo hi) ∧
          ∀ c' N : ℝ, N ≤ N₀ → vanishCloseLowConfined Ls N δ c' C₀
            (√(1 + 2 * oscillatorAlpha p)) (4 * (Cβ * oscillatorAlpha p))
            (rayGeomTransverseStates Ls f α L N (1 / 8)) := by
  have hC₀n : 20 * C₀ * n₀ ≤ 1 := by linarith only [hn₁, hn₀]
  have hn₂ : n₀ ≤ 1 / 20 := by
    have h := mul_nonneg hC₀ hn₀.le
    linarith only [hn₁, h]
  let c₄ := n₀ / (4 * (1 + C₀))
  have hc₄ : 0 < c₄ := by positivity
  have hc₄' : (1 + C₀) * c₄ = n₀ / 4 := by
    dsimp only [c₄]
    have h : (1 + C₀) ≠ 0 := by positivity
    field_simp
  have hc₄n : C₀ * c₄ ≤ n₀ / 4 := by linarith only [hc₄', hc₄]
  have hc₄₁ : c₄ ≤ 1 / 4 := by
    have h := mul_nonneg hC₀ hc₄.le
    linarith only [hc₄', h, hn₂]
  obtain ⟨Cχ, hCχ, hcut⟩ := exists_overlap_cutoff_le hC₀
  obtain ⟨A₀, hconf⟩ := exists_eventually_confined (Cb := 4 * Cβ) hC hC₀ (by positivity) hN₀
  refine ⟨c₄, hc₄, fun d hd ↦ ?_⟩
  obtain ⟨Λ₁, hΛ₁, hbox⟩ := exists_eventually_box_outer_fields hC hC₀ hM d hd
  obtain ⟨Λ₂, hΛ₂, hconf⟩ := hconf d hd
  refine ⟨max Λ₁ Λ₂, hΛ₁.trans (le_max_left _ _), fun Λ hΛ c hc ϖ ℓ hϖ hℓ ↦ ?_⟩
  have hΛ' : 1 ≤ Λ := hΛ₁.trans ((le_max_left _ _).trans hΛ)
  filter_upwards [hbox Λ ((le_max_left _ _).trans hΛ) c hc ℓ hℓ,
    hconf Λ ((le_max_right _ _).trans hΛ) c hc,
    eventually_core_slope_fields eG hn hℓ hϖ hC₀ (n₀ := n₀) (by linarith only [hn₂]) hC₀n,
    eventually_rayGeomPathBudget hℓ hϖ hC hC₀ hn₀ hc₄ hCχ,
    eventually_roundedOddExponent_le_pow_div_hundred hℓ 22,
    eventually_rayGeom_slope_budgets hC hC₀ hΛ' hc hℓ, eventually_three_lt_radial_scale hℓ,
    tendsto_radialCut_atTop.eventually_ge_atTop A₀, eventually_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
    with ε hbox hconf hcore hbudget hpow hrange hlarge hKA hε hε₁
  intro p hodd hround α L K Ω hΩ rate L₁ L₂ δ margin q r base corr hq hqr hL₁ hL₂ η w₀ hmar hη hmη
    hw₀ hf h₁ h₂ hgeom R ι center g fb Gc hs hbase hR hRq hq₁ hcone hδ Ls f
  have hε₀ : (0 : ℝ) < ε := hε
  have hα22 : α ≤ ε ^ 22 := by
    have h := hpow p hodd hround
    have h' : ε ^ 22 / 100 ≤ ε ^ 22 := div_le_self (by positivity) (by norm_num)
    exact h.trans h'
  have hp₁ : (0 : ℝ) < (p : ℝ) - 1 := by
    unfold oddExponentParameter at hround
    linarith only [(abs_le.mp hround).1, hlarge]
  have hα : 0 < α := div_pos two_pos hp₁
  have pw (k : ℕ) (hk : k ≤ 22) : α ≤ ε ^ k := hα22.trans (pow_le_pow_of_le_one hε₀.le hε₁.le hk)
  have hb := hbudget α hα hα22
  have hL : 0 < L := hb.L_pos
  have hK₂ : 2 ≤ K := hb.two_le_K
  have hK : 0 < K := two_pos.trans_le hK₂
  have hLle : L ≤ 1 := (hrange α hα hα22).1.L_le
  have hB : ε ^ n ≤ (1 + ϖ) * ε := by
    have h : ε ^ n ≤ ε := pow_le_of_le_one hε₀.le hε₁.le (by omega)
    linarith only [h, mul_nonneg hϖ hε₀.le]
  have hBr : ε ^ n * ‖rate‖ ≤ (1 + ϖ) * ε := by
    have e : ‖rate‖ = ε⁻¹ * ‖Ω‖ := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hε₀.le]
    have h : ε ^ n ≤ ε ^ 2 := pow_le_pow_of_le_one hε₀.le hε₁.le (by omega)
    rw [e]
    calc ε ^ n * (ε⁻¹ * ‖Ω‖) ≤ ε ^ 2 * (ε⁻¹ * ϖ) := by gcongr
      _ = ϖ * ε := by field_simp
      _ ≤ (1 + ϖ) * ε := by linarith only [hε₀]
  have hdata := hs.phaseData eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂ hgeom R hbase hα hL
    hK hb.scale hRq hcone
  refine ⟨fun lo hi hlo hhi ↦ ?_, fun c' N hN ↦ ?_⟩
  · obtain ⟨hpacket, htan, houter⟩ := hbox α hα hα22 hdata hδ hlo hhi
    have hspeed := hs.speed_overlap hα hb.α_le hL hK hb.scale
    obtain ⟨-, hslope⟩ := hcore α Ω hα (by simpa only [pow_one] using pw 1 (by norm_num)) hΩ δ hq
      hqr hL₁ hL₂ hmar hη.le hmη hw₀ hf h₁ h₂ hgeom R (s₀ := 1) (B := 514) (Δ := n₀) (lo := lo)
      (hi := hi) hq₁ (by norm_num) le_rfl hlo hbase (hs.smooth.of_le (by simp)) one_pos
      (hs.smooth.deriv').contDiffOn hs.slope_zero
      (fun x hx ↦ ⟨(hs.range x hx).1, (hs.range x hx).2, hs.ode x hx.ne'⟩) hs.matching
      (fun ξ hξ ↦ (hspeed ξ hξ.1).2) (fun θ y hy ↦ (hs.ball θ y hy).2)
    obtain ⟨hslope₁, hslope₂⟩ := hslope δ
    rw [← two_mul] at hslope₁ hslope₂
    obtain ⟨ξ₀, ⟨D⟩⟩ := rayGeom_pathEstimates_of_fields eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf
      h₁ h₂ hgeom R hs hbase hα hC hΛ' hR hRq hcone hlo hC₀ hn₀ hn₂ hC₀n hc₄ hc₄₁ hc₄n hCχ hB hBr hb
      hcut hslope₁ hslope₂ hpacket htan houter
    exact ⟨⟨ξ₀, ⟨D⟩⟩, vanishCloseControlledBoxGeometry_of_estimates Ls hR hlo D⟩
  · have hosc : oscillatorAlpha p = α := rfl
    rw [hosc]
    exact hconf α hα (pw 6 (by norm_num)) L K hL hLle (by linarith only [hb.scale]) hKA hdata hδ hN
      (abs_sqrt_one_add_sub_one_le hα.le) (le_of_eq (by ring))

end NLW

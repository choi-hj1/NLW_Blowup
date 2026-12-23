module

public import NLW.Acoustic.VanishCloseRayGeomLowParts
public import NLW.Acoustic.VanishCloseRayGeomAssembly
public import NLW.Acoustic.OddExponentParameter
public import NLW.Oscillator.Energy

import NLW.Acoustic.VanishCloseRayGeomAxisFrozen
import NLW.Acoustic.VanishCloseRayGeomLowBudget
import NLW.Acoustic.VanishCloseRayGeomPrimitiveFrozen
import NLW.Acoustic.VanishCloseSlopeFields
import NLW.Scalar.RoundedExponentPowerBounds
import all NLW.Acoustic.OddExponentParameter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Class (ii) for the glued seed

Proposition 7.1, class (ii): complete paths with `0 ≤ k ≤ N`, `N ≤ N₀`, whose control is within
`O(α)` of a fixed one of `± √(1 + 2 α)` below the threshold. The set of states contains all these
paths; on it there are an orientation through the center and the weighted geometry
`ResolvedRayWeightedGeometry`, the input for (7.4).

The order of the constants is that of Table 1: `C`, `C₀`, `N₀`, `Cβ` are numerical; then `d`, `Λ`
and the sign constant `c` of the angular construction, with the constant `C₁` of (2.11); the number
`η_*` is below a bound `η₀` chosen after `C`, `C₀`, `N₀`, `Cβ`; then the bound `ϖ` of the
frequencies and the scale `ℓ`; then `ε`; then the odd exponent; then the seed; then the damping `δ`.

* `exists_eventually_glued_low_geometry`: the states with their confinement, orientation and weighted
  geometry.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayT" => TorusRayPhase Space
local notation "RayR" => ResolvedRayPhase Space
local notation "Angles" => ℝ × ℝ
local notation "Seed" => Angles × ℝ × Space

/-- `√(1 + 2 α)` is within `α` of one. -/
private theorem abs_copy_speed_sub_one_le {α : ℝ} (hα : 0 ≤ α) : |√(1 + 2 * α) - 1| ≤ α := by
  have h₁ : 1 ≤ √(1 + 2 * α) := Real.one_le_sqrt.mpr (by linarith only [hα])
  have h₂ : √(1 + 2 * α) ≤ 1 + α := Real.sqrt_le_iff.mpr
    ⟨by linarith only [hα], by linarith only [sq_nonneg α]⟩
  rw [abs_of_nonneg (by linarith only [h₁])]
  linarith only [h₂]

private theorem eventually_mul_le (D : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, D * ε ≤ b := by
  have h₀ : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h : Tendsto (fun ε : ℝ ↦ D * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using h₀.const_mul D
  exact (h.eventually (gt_mem_nhds hb)).mono fun _ h ↦ h.le

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- **Proposition 7.1, class (ii), for the glued seed.** For every top magnitude `N ≤ N₀` there is a
set of low states which contains every complete class (ii) path, with an orientation and the
weighted geometry for the copy speed `√(1 + 2 α)`. The hypotheses on the phase are those of
`RayGeomSeed` and (2.11) in the form `RayPhasePrimitive`; the regularity, the periods, the gap and
the slope of the base are those which define the frozen symbols. -/
theorem exists_eventually_glued_low_geometry (eG : E ≃L[ℝ] (ℝ × ℝ) × Space) {n : ℕ} (hn : 3 ≤ n)
    {C C₀ N₀ Cβ : ℝ} (hC : 1 ≤ C) (hC₀ : 0 ≤ C₀) (hN₀ : 0 < N₀) (hCβ : 0 ≤ Cβ) :
    ∃ η₀ > 0, ∀ d : ℝ, 0 < d → ∃ Λ₀ : ℝ, 1 ≤ Λ₀ ∧ ∀ Λ : ℝ, Λ₀ ≤ Λ → ∀ c : ℝ, 0 < c →
      ∀ C₁ : ℝ, 0 ≤ C₁ → ∀ ηs : ℝ, 0 ≤ ηs → ηs ≤ η₀ → ∀ ϖ ℓ : ℝ, 0 ≤ ϖ → 0 < ℓ →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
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
          {g : ℝ → ℝ} {fb : Angles × Space → ℝ} {Gc Zs : Seed → ℝ},
          RayGeomSeed n α L K ε Λ d C c rate center g fb Gc →
          base ∘ eG.symm = graphTrialGluedBase α L K ε (hyperboloidReferenceHeight g) fb Gc →
          RayPhasePrimitive (nullSphereRadius (α * L)) K ε ηs C C₁ L₁ L₂ rate Gc Zs →
          0 < R → R < q → 1 ≤ q → q ≤ fullConeSimilarityRadius α L → |δ| ≤ 1 →
          let Ls := graphJoinFrozenSymbols eG rate δ hq hqr hL₁ hL₂ hmar hη.le hmη hw₀ hf h₁ h₂
            hgeom R
          ∀ c' N : ℝ, N ≤ N₀ → ∃ states : Set RayR, states ⊆ vanishCloseLowStates Ls N ∧
            vanishCloseLowConfined Ls N δ c' C₀ (√(1 + 2 * oscillatorAlpha p))
              (4 * (Cβ * oscillatorAlpha p)) states ∧
            ∃ o : ResolvedRayOrientation states (resolvedRayVelocity Ls.k Ls.mom Ls.Ω δ) C₀,
              Nonempty (ResolvedRayWeightedGeometry o (√(1 + 2 * oscillatorAlpha p))) := by
  -- the numerical constants
  let n₀ := 1 / (20 * (1 + C₀))
  have hn₀ : 0 < n₀ := by positivity
  have hn₀' : 20 * (1 + C₀) * n₀ = 1 := by
    dsimp only [n₀]
    field_simp
  have hC₀n : 20 * C₀ * n₀ ≤ 1 := by linarith only [hn₀', hn₀]
  have hn₂ : n₀ ≤ 1 / 20 := by linarith only [hn₀', mul_nonneg hC₀ hn₀.le]
  let c₄ := n₀ / (4 * (1 + C₀))
  have hc₄ : 0 < c₄ := by positivity
  have hc₄' : (1 + C₀) * c₄ = n₀ / 4 := by
    dsimp only [c₄]
    have h : (1 + C₀) ≠ 0 := by positivity
    field_simp
  have hc₄n : C₀ * c₄ ≤ n₀ / 4 := by linarith only [hc₄', hc₄]
  have hc₄₁ : c₄ ≤ 1 / 4 := by linarith only [hc₄', mul_nonneg hC₀ hc₄.le, hn₂]
  obtain ⟨Cχ, hCχ, hcut⟩ := exists_overlap_cutoff_le hC₀
  obtain ⟨A₀, hconf⟩ := exists_eventually_confined (Cb := 4 * Cβ) hC hC₀ (by positivity) hN₀
  obtain ⟨τ₀, hτ₀, horient⟩ := exists_transverse_orientation
  let τ := min τ₀ (n₀ / 8)
  have hτ : 0 < τ := lt_min hτ₀ (by positivity)
  have hτn : τ ≤ n₀ / 8 := min_le_right _ _
  let b₂ := 1 / (4 * (1 + C₀))
  have hb₂ : 0 < b₂ := by positivity
  have hb₂' : C₀ * b₂ ≤ 1 / 4 := by
    have h : (1 + C₀) * b₂ = 1 / 4 := by
      dsimp only [b₂]
      field_simp
    linarith only [h, hb₂]
  let b₁ := 1 / (8 * max C₀ 1)
  have hm₁ : 0 < max C₀ 1 := lt_max_of_lt_right one_pos
  have hb₁ : 0 < b₁ := by positivity
  have hb₁' : max C₀ 1 * b₁ = 1 / 8 := by
    dsimp only [b₁]
    field_simp
  have hC' : 0 < C := one_pos.trans_le hC
  refine ⟨b₂ / 2, half_pos hb₂, fun d hd ↦ ?_⟩
  obtain ⟨Λ₁, hΛ₁, hconf⟩ := hconf d hd
  refine ⟨max Λ₁ (2 * C / b₂), hΛ₁.trans (le_max_left _ _),
    fun Λ hΛ c hc C₁ hC₁ ηs hηs hηs₀ ϖ ℓ hϖ hℓ ↦ ?_⟩
  have hΛ' : 1 ≤ Λ := hΛ₁.trans ((le_max_left _ _).trans hΛ)
  have hΛC : C / Λ ^ 2 ≤ b₂ / 2 := by
    have h₁ : 2 * C ≤ Λ * b₂ := (div_le_iff₀ hb₂).mp ((le_max_right _ _).trans hΛ)
    have h₂ : Λ ≤ Λ ^ 2 := le_self_pow₀ hΛ' two_ne_zero
    rw [div_le_iff₀ (by positivity)]
    have h₃ := mul_le_mul_of_nonneg_right h₂ hb₂.le
    linarith only [h₁, h₃]
  filter_upwards [hconf Λ ((le_max_left _ _).trans hΛ) c hc,
    eventually_core_slope_fields eG hn hℓ hϖ hC₀ (n₀ := n₀) (by linarith only [hn₂]) hC₀n,
    eventually_rayGeomPathBudget hℓ hϖ hC hC₀ hn₀ hc₄ hCχ,
    eventually_roundedOddExponent_le_pow_div_hundred hℓ 22,
    eventually_rayGeom_slope_budgets hC hC₀ hΛ' hc hℓ, eventually_three_lt_radial_scale hℓ,
    tendsto_radialCut_atTop.eventually_ge_atTop (max 4 A₀), eventually_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one),
    eventually_rayGeom_weight_budget hC hC₀ hC₁ hb₁, eventually_rayGeom_core_budget hn hℓ hϖ hb₂,
    eventually_core_slope_budgets hn hℓ hϖ hC₀,
    eventually_mul_le ((4 + C₀) * (2 * (1 + ϖ))) (show 0 < n₀ / 16 by positivity),
    eventually_mul_le (1 + ϖ) (show (0 : ℝ) < 1 / 64 by norm_num),
    eventually_mul_le (20 * (1 + ϖ)) hτ]
    with ε hconf hcore hbudget hpow hrange hlarge hKA hε hε₁ hweight hcoreb haxisb ha₁ ha₂ ha₃
  intro p hodd hround α L K Ω hΩ rate L₁ L₂ δ margin q r base corr hq hqr hL₁ hL₂ η w₀ hmar hη hmη
    hw₀ hf h₁ h₂ hgeom R ι center g fb Gc Zs hs hbase hZ hR hRq hq₁ hcone hδ Ls c' N hN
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
  have hαε : α ≤ ε := by simpa only [pow_one] using pw 1 (by norm_num)
  have hb := hbudget α hα hα22
  obtain ⟨hr, hfar, hsm⟩ := hrange α hα hα22
  have hL : 0 < L := hb.L_pos
  have hK₂ : 2 ≤ K := hb.two_le_K
  have hK : 0 < K := two_pos.trans_le hK₂
  have hK₄ : 4 ≤ K := (le_max_left _ _).trans hKA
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
  have hosc : oscillatorAlpha p = α := rfl
  -- the pointwise fields over a box which contains the unit directions
  obtain ⟨lo, hi, hlo, hbox⟩ := exists_unit_mem_box Ls
  have hspeed := hs.speed_overlap hα hb.α_le hL hK hb.scale
  obtain ⟨-, hslope⟩ := hcore α Ω hα hαε hΩ δ hq hqr hL₁ hL₂ hmar hη.le hmη hw₀ hf h₁ h₂ hgeom R
    (s₀ := 1) (B := 514) (Δ := n₀) (lo := lo) (hi := hi) hq₁ (by norm_num) le_rfl hlo hbase
    (hs.smooth.of_le (by simp)) one_pos (hs.smooth.deriv').contDiffOn hs.slope_zero
    (fun x hx ↦ ⟨(hs.range x hx).1, (hs.range x hx).2, hs.ode x hx.ne'⟩) hs.matching
    (fun ξ hξ ↦ (hspeed ξ hξ.1).2) (fun θ y hy ↦ (hs.ball θ y hy).2)
  obtain ⟨hslope₁, hslope₂⟩ := hslope δ
  rw [← two_mul] at hslope₁ hslope₂
  obtain ⟨ξ₀, ⟨D⟩⟩ := rayGeom_pathFields_of_fields eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁
    h₂ hgeom R hs hbase hα hC hΛ' hR.le hRq hcone hlo hC₀ hn₀ hn₂ hC₀n hc₄ hc₄₁ hc₄n hCχ hB hBr hb
    hcut hslope₁ hslope₂ (fun x hx ↦ lt_norm_of_mem_rayGeomPacket hα hL hK₄ hx)
    (fun x hx hxa hxp hreg v hv hn hnV ↦ by
      obtain ⟨hp, hxR, hζ⟩ := vanishCloseTorusBox_base hlo hx
      have hxp' : 2 < rayGeomKappa α L x.2.1 := not_le.mp hxp
      have hκ : rayGeomKappa α L x.2.1 ∈ Icc (2 : ℝ) K :=
        ⟨hxp'.le, (interiorSimilarityRadius_le_iff hα hL hK.le x.2.1).1 hxa⟩
      have hk : 0 < Ls.k x := by
        obtain ⟨x', hx', rfl⟩ := hx
        rw [Ls.k_logFaceRayToTorus_box hlo hx']
        exact hlo.trans_le (vanishCloseRayBox_magnitude hx').1
      exact hdata.outer_slope hr hδ hv hfar hsm hp hxR hκ hk hreg hn hnV)
  -- the axis fields
  have hβ : α * ε * ((1 + ϖ) * ε) / 2 ≤ (1 + ϖ) * ε / 2 := by
    have h₃ : α * ε ≤ 1 := by
      calc α * ε ≤ 1 * 1 := mul_le_mul (hαε.trans hε₁.le) hε₁.le hε₀.le zero_le_one
        _ = 1 := one_mul 1
    have h₄ : 0 ≤ (1 + ϖ) * ε := by positivity
    have h₅ := mul_le_mul_of_nonneg_right h₃ h₄
    linarith only [h₅]
  obtain ⟨hsm₁, hsm₂⟩ := haxisb α Ω hα hαε hΩ
  obtain ⟨ρ, -, hA⟩ := frozen_axis_fields eG rate δ hq hqr hL₁ hL₂ hmar hη.le hmη hw₀ hf h₁ h₂ hgeom
    R hs hbase hα hb.α_le hL hK hb.scale hε₀.le hB hBr hR.le hq₁ (C₀ := C₀) (n₀ := n₀)
    (e₀ := n₀ / 16) (τ := τ) hC₀ (by
      have h₃ := mul_le_mul_of_nonneg_left hβ (show 0 ≤ (4 + C₀) * 4 by positivity)
      linarith only [h₃, ha₁]) (by linarith only [hβ, ha₂])
    (by linarith only [hβ, ha₃, hτ, mul_pos (show 0 < 1 + ϖ by positivity) hε₀])
    (by linarith only [hτn, hn₂]) hsm₁ hsm₂ (by linarith only [hn₂]) hC₀n
  obtain ⟨o⟩ := horient D hs.speed_zero hA hR.le hlo hbox hn₂ (by linarith only [hn₀]) hτ.le
    (min_le_left _ _) hτn N
  -- the weighted geometry
  obtain ⟨w₁, w₂, w₃⟩ := hweight α hα hα22
  obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆⟩ := hcoreb α Ω hα hαε hΩ
  have hZt := frozen_primitive_data eG rate δ hq hqr hL₁ hL₂ hmar hη.le hmη hw₀ hf h₁ h₂ hgeom
    (R := R) hbase hs.matching hα hL hK hb.scale hZ
    (fun y hy ↦ hdata.kappa_gt hα hL hr.αL_lt hcone hy)
  refine ⟨rayGeomTransverseStates Ls (pathFrozenPhase eG L₁ L₂ base corr) α L N (1 / 8),
    rayGeomTransverseStates_subset _ _ _ _ _ _, ?_, o, ?_⟩
  · rw [hosc]
    exact hconf α hα (pw 6 (by norm_num)) L K hL hr.L_le (by linarith only [hb.scale])
      ((le_max_right _ _).trans hKA) hdata hδ hN (abs_copy_speed_sub_one_le hα.le)
      (le_of_eq (by ring))
  · have hcl : 0 ≤ rayGeomCoreLoss α L K ε ((1 + ϖ) * ε ^ 2) (ϖ ^ 2) := by
      rw [rayGeomCoreLoss]
      positivity
    rw [hosc]
    exact hdata.transverse_geometry hr hcone w₁ w₂ hZ hZt D hbox (b₁ := b₁) (b₂ := b₂) hC₁ hηs hC₀ hcl
      (fun x hx hxR hxK hu ↦ hs.core_error eG rate δ hq hqr hL₁ hL₂ hmar hη.le hmη hw₀ hf h₁ h₂
        hgeom hbase hα (hb.α_le.trans (by norm_num)) hL hK hb.scale hε₀.le k₁ k₂ k₃ k₄ k₅ hR hq₁ hx
          hxR hxK hu)
      w₃ (max_le k₆ (by linarith only [hηs₀, hΛC])) (by linarith only [hb₁', hb₂']) o

end NLW

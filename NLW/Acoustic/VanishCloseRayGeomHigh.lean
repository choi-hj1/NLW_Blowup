module

public import NLW.Acoustic.VanishCloseRayGeomNullLight
public import NLW.Acoustic.VanishCloseRayGeomAssembly
public import NLW.Acoustic.OddExponentParameter

import NLW.Acoustic.VanishCloseRayGeomNullBudget
import NLW.Acoustic.VanishCloseSlopeFields
import NLW.Scalar.RoundedExponentPowerBounds
import all NLW.Acoustic.OddExponentParameter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Class (i) with unbounded magnitudes for the glued seed

Proposition 7.1, class (i), with Lemmas 7.3 and 7.5: complete paths with `1 ≤ k ≤ C_p` for an
arbitrary finite `C_p`, control bounded by `C₀`, and control one fixed sign on every interval where
`k > M`.

The order of the constants is: `C`, `C₀`, `M`; `d`; `Λ`; `c`; `ϖ`, `ℓ`; then `ε`; then the odd
exponent; then the seed; then the damping `0 ≤ δ ≤ 1`. The constant `C_p` of the path is last.

* `exists_eventually_glued_high_geometry`: the field `high_paths` of `GraphJoinPlateauHighFaceData`
  for the frozen symbols of the glued seed.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayT" => TorusRayPhase Space
local notation "Angles" => ℝ × ℝ
local notation "Seed" => Angles × ℝ × Space

/-- A complete path of class (i) is a controlled ray, and its states belong to the box
`[1, C_p]`. -/
theorem rayGeomControlled_of_region {R δ C₀ Cp : ℝ} {S : GraphJoinPlateauLimitSymbols R}
    {y : ℝ → RayT} {v : ℝ → ℝ}
    (hy : single_band_admissible_path (vanishCloseTorusRegion R) S.k Cp C₀
      (torusRayVelocity S.k S.mom S.Ω δ) y v) :
    RayGeomControlled S δ C₀ Cp y v ∧
      single_band_admissible_path (vanishCloseTorusBox S 1 Cp) (fun q ↦ S.k q / 1) Cp C₀
        (torusRayVelocity S.k S.mom S.Ω δ) y v := by
  obtain ⟨hr, hk, hv, hac, hd, hvb⟩ := hy
  have hpos (t : ℝ) : 0 < S.k (y t) := one_pos.trans_le (hk t).1
  refine ⟨⟨fun t ↦ (hr (mem_univ t)).1, fun t ↦ (hr (mem_univ t)).2, hpos, fun t ↦ (hk t).2, hac,
    hd, hvb⟩, fun t _ ↦ ?_, fun t ↦ ?_, hv, hac, hd, hvb⟩
  · exact mem_vanishCloseTorusBox_of_magnitude S (hr (mem_univ t)).1 (hr (mem_univ t)).2 (hpos t)
      (hk t)
  · change S.k (y t) / 1 ∈ Icc 1 Cp
    rw [div_one]
    exact hk t

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- **Proposition 7.1, class (i), for the glued seed.** The hypotheses on the phase are those of
`RayGeomSeed`, with constant `C` and accuracy `ε ^ n`, `n ≥ 3`, and the normalization of the
background at `κ = 1`. The closed ball of the paths lies in `κ ≥ -1/8`. The regularity, the periods,
the gap and the slope of the base are those which define the frozen symbols. -/
theorem exists_eventually_glued_high_geometry (eG : E ≃L[ℝ] (ℝ × ℝ) × Space) {n : ℕ} (hn : 3 ≤ n)
    {C C₀ M : ℝ} (hC : 1 ≤ C) (hC₀ : 0 ≤ C₀) (hM : 0 < M) :
    ∀ d : ℝ, 0 < d → ∃ Λ₀ : ℝ, 1 ≤ Λ₀ ∧ ∀ Λ : ℝ, Λ₀ ≤ Λ → ∀ c : ℝ, 0 < c →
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
          g (radialXi α L 1) = radialXi α L 1 →
          0 ≤ R → R < q → 1 ≤ q → q ≤ fullConeSimilarityRadius α L →
          (∀ y ∈ closedBall (0 : Space) R, -(1 / 8) ≤ rayGeomKappa α L y) → 0 ≤ δ → δ ≤ 1 →
          vanishCloseClassOneGeometry (graphJoinFrozenSymbols eG rate δ hq hqr hL₁ hL₂ hmar hη.le
            hmη hw₀ hf h₁ h₂ hgeom R) δ C₀ M := by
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
  have hC' : 0 < C := one_pos.trans_le hC
  have hkM : 0 < rayGeomLightConst C * M := by
    unfold rayGeomLightConst
    positivity
  obtain ⟨A₀, hA₀, htan⟩ := exists_eventually_half_lt_abs_cosine_of_slab hC hC₀ hkM one_pos
  intro d hd
  obtain ⟨Λ₀, hΛ₀, htan⟩ := htan d hd
  refine ⟨Λ₀, hΛ₀, fun Λ hΛ c hc ϖ ℓ hϖ hℓ ↦ ?_⟩
  have hΛ' : 1 ≤ Λ := hΛ₀.trans hΛ
  filter_upwards [htan Λ hΛ c hc,
    eventually_core_slope_fields eG hn hℓ hϖ hC₀ (n₀ := n₀) (by linarith only [hn₂]) hC₀n,
    eventually_rayGeomPathBudget hℓ hϖ hC hC₀ hn₀ hc₄ hCχ, eventually_rayGeomNullBudget hℓ hϖ hC,
    eventually_roundedOddExponent_le_pow_div_hundred hℓ 22,
    eventually_rayGeom_slope_budgets hC hC₀ hΛ' hc hℓ, eventually_three_lt_radial_scale hℓ,
    tendsto_radialCut_atTop.eventually_ge_atTop (max 4 (A₀ + 2)), eventually_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
    with ε htan hcore hbudget hnull hpow hrange hlarge hKA hε hε₁
  intro p hodd hround α L K Ω hΩ rate L₁ L₂ δ margin q r base corr hq hqr hL₁ hL₂ η w₀ hmar hη hmη
    hw₀ hf h₁ h₂ hgeom R ι center g fb Gc hs hbase hnorm hR hRq hq₁ hcone hwall hδ hδ₁ Cp y v hy
    hsign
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
  have hbn := hnull α hα hα22
  obtain ⟨hr, hfar, hsm⟩ := hrange α hα hα22
  have hL : 0 < L := hb.L_pos
  have hK₂ : 2 ≤ K := hb.two_le_K
  have hK : 0 < K := two_pos.trans_le hK₂
  have hK₄ : 4 ≤ K := (le_max_left _ _).trans hKA
  have hKA' : A₀ + 2 ≤ K := (le_max_right _ _).trans hKA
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
  have hδ' : |δ| ≤ 1 := abs_le.mpr ⟨by linarith only [hδ], hδ₁⟩
  obtain ⟨hγ, hbox⟩ := rayGeomControlled_of_region hy
  -- Lemma 7.3 on the slab `κ ≤ A₀`, then Lemma 7.5
  have hlight := rayGeom_light eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁ h₂ hgeom hs hbase
    hnorm hbn hΛ' hB hBr hcone hRq hwall hδ hδ₁ hA₀ (by linarith only [hKA']) hM y v hy hsign
  have hcos (t : ℝ) (ht : y t ∈ rayGeomPacket α L) := htan α hα (pw 6 (by norm_num)) L K hL hr.L_le
    hr.core (by linarith only [hKA']) hdata hδ' hγ hlight t ht (hy.2.1 t).1
  -- the pointwise estimates over the box `[1, C_p]`
  let Ls := graphJoinFrozenSymbols eG rate δ hq hqr hL₁ hL₂ hmar hη.le hmη hw₀ hf h₁ h₂ hgeom R
  have hspeed := hs.speed_overlap hα hb.α_le hL hK hb.scale
  obtain ⟨-, hslope⟩ := hcore α Ω hα (by simpa only [pow_one] using pw 1 (by norm_num)) hΩ δ hq hqr
    hL₁ hL₂ hmar hη.le hmη hw₀ hf h₁ h₂ hgeom R (s₀ := 1) (B := 514) (Δ := n₀) (lo := 1) (hi := Cp)
    hq₁ (by norm_num) le_rfl one_pos hbase (hs.smooth.of_le (by simp)) one_pos
    (hs.smooth.deriv').contDiffOn hs.slope_zero
    (fun x hx ↦ ⟨(hs.range x hx).1, (hs.range x hx).2, hs.ode x hx.ne'⟩) hs.matching
    (fun ξ hξ ↦ (hspeed ξ hξ.1).2) (fun θ y hy ↦ (hs.ball θ y hy).2)
  obtain ⟨hslope₁, hslope₂⟩ := hslope δ
  rw [← two_mul] at hslope₁ hslope₂
  obtain ⟨ξ₀, ⟨D⟩⟩ := rayGeom_pathFields_of_fields eG rate δ hq hqr hL₁ hL₂ hmar hη hmη hw₀ hf h₁
    h₂ hgeom R hs hbase hα hC hΛ' hR hRq hcone one_pos hC₀ hn₀ hn₂ hC₀n hc₄ hc₄₁ hc₄n hCχ hB hBr hb
    hcut hslope₁ hslope₂ (fun x hx ↦ lt_norm_of_mem_rayGeomPacket hα hL hK₄ hx)
    (fun x hx hxa hxp hreg v hv hn hnV ↦ by
      obtain ⟨hp, hxR, hζ⟩ := vanishCloseTorusBox_base one_pos hx
      have hxp' : 2 < rayGeomKappa α L x.2.1 := not_le.mp hxp
      have hκ : rayGeomKappa α L x.2.1 ∈ Icc (2 : ℝ) K :=
        ⟨hxp'.le, (interiorSimilarityRadius_le_iff hα hL hK.le x.2.1).1 hxa⟩
      have hk : 0 < Ls.k x := by
        obtain ⟨x', hx', rfl⟩ := hx
        rw [Ls.k_logFaceRayToTorus_box one_pos hx']
        exact one_pos.trans_le (vanishCloseRayBox_magnitude hx').1
      exact hdata.outer_slope hr hδ' hv hfar hsm hp hxR hκ hk hreg hn hnV)
  exact D.regional hR one_pos hbox fun t ht ↦ lt_trans (by linarith only [hn₂]) (hcos t ht)

end NLW

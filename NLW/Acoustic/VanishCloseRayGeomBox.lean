module

public import NLW.Acoustic.VanishCloseRayGeomSlope
public import NLW.Acoustic.VanishCloseRayGeomBudget

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The outer fields of the path estimates on a box of magnitudes

Lemma 7.5 and step 1 of the proof of Lemma 7.6, for the complete paths over a box `lo ≤ k ≤ hi` with
`hi ≤ M lo`. These are the fields `packet_outer`, `tangency` and `outer_slope` of
`VanishClosePathEstimates`, where the packet region is `κ ≤ 2`.

The constants are chosen in the order: `C`, `C₀`, `M`; `d`; `Λ`; `c`; `ℓ`; `ε`; `α ≤ ε ^ 22`. The
scale `ℓ` comes after the angular construction, on which it depends. No lower bound on the magnitude
other than `lo` is used, and Lemma 7.3 is not needed, because the box already bounds `k / lo` by
`M`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayT" => TorusRayPhase Space
local notation "Base" => TorusPhase × Space
local notation "Angles" => ℝ × ℝ
local notation "Seed" => Angles × ℝ × Space

/-- The states with `κ ≤ 2`. -/
@[expose] def rayGeomPacket (α L : ℝ) : Set RayT := {x | rayGeomKappa α L x.2.1 ≤ 2}

/-- The packet region lies strictly outside the interface radii. -/
theorem lt_norm_of_mem_rayGeomPacket {α L K : ℝ} (hα : 0 < α) (hL : 0 < L) (hK : 4 ≤ K) {x : RayT}
    (hx : x ∈ rayGeomPacket α L) : interiorSimilarityRadius α L (3 * K / 4) < ‖x.2.1‖ := by
  by_contra! hc
  have hαL := mul_pos hα hL
  have hx' : rayGeomKappa α L x.2.1 ≤ 2 := hx
  have hn := norm_nonneg x.2.1
  rw [interiorSimilarityRadius, le_div_iff₀ (by positivity)] at hc
  rw [rayGeomKappa_eq, div_le_iff₀ (by positivity)] at hx'
  have h₁ : 0 < α * L * (1 + ‖x.2.1‖) := by positivity
  have h₂ := mul_le_mul_of_nonneg_left hK h₁.le
  linarith only [hc, hx', h₁, h₂]

/-- **Lemma 7.5 and the outer slope over a box of magnitudes.** The conclusion is stated for every
measurable control bounded by `C₀`, and for every complete path over the box. -/
theorem exists_eventually_box_outer_fields {C C₀ M : ℝ} (hC : 1 ≤ C) (hC₀ : 0 ≤ C₀)
    (hM : 0 < M) :
    ∀ d : ℝ, 0 < d → ∃ Λ₀ : ℝ, 1 ≤ Λ₀ ∧ ∀ Λ : ℝ, Λ₀ ≤ Λ → ∀ c : ℝ, 0 < c →
      ∀ ℓ : ℝ, 0 < ℓ → ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ α : ℝ, 0 < α → α ≤ ε ^ 22 →
        let L := ε ^ 2 * ℓ
        let K := radialCut ε
        ∀ {R : ℝ} {ι : Type*} {S : GraphJoinPlateauLimitSymbols R} {f : Base → ℝ} {q δ : ℝ}
          {rate : Angles} {center : ι → Metric.sphere (0 : Space) (nullSphereRadius (α * L))}
          {Gc : Seed → ℝ},
          RayGeomPhaseData S f q α L K ε Λ d C c rate center Gc → |δ| ≤ 1 →
          ∀ {lo hi : ℝ}, 0 < lo → hi ≤ M * lo →
          let no := S.pathCosine (pathOuterCoordinate f)
          (∀ x ∈ rayGeomPacket α L, interiorSimilarityRadius α L (3 * K / 4) < ‖x.2.1‖) ∧
          (∀ (Cp : ℝ) (y : ℝ → RayT) (v : ℝ → ℝ),
            single_band_admissible_path (vanishCloseTorusBox S lo hi) (fun x ↦ S.k x / lo) Cp C₀
              (torusRayVelocity S.k S.mom S.Ω δ) y v →
              ∀ t, y t ∈ rayGeomPacket α L → 1 / 2 < |no (y t)|) ∧
          ∀ x ∈ vanishCloseTorusBox S lo hi, interiorSimilarityRadius α L K ≤ ‖x.2.1‖ →
            x ∉ rayGeomPacket α L → DifferentiableAt ℝ no x → ∀ v, |v| ≤ C₀ → |no x| ≤ 1 / 4 →
              6 * C₀ * |no x| ≤ 1 →
                1 / (128 * C ^ 2) / α ≤ fderiv ℝ no x (torusRayVelocity S.k S.mom S.Ω δ x v) := by
  obtain ⟨A₀, hA₀⟩ := exists_eventually_half_lt_abs_cosine hC hC₀ hM one_pos
  intro d hd
  obtain ⟨Λ₀, hΛ₀, h₁⟩ := hA₀ d hd
  refine ⟨Λ₀, hΛ₀, fun Λ hΛ c hc ℓ hℓ ↦ ?_⟩
  filter_upwards [h₁ Λ hΛ c hc, eventually_rayGeom_slope_budgets hC hC₀ (hΛ₀.trans hΛ) hc hℓ,
    eventually_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one),
    tendsto_radialCut_atTop.eventually_ge_atTop (max 4 A₀)]
    with ε htan hslope hε hε₁ hK α hα hαε L K R ι S f q δ rate center Gc hdata hδ lo hi hlo hhi no
  have hε₀ : (0 : ℝ) < ε := hε
  obtain ⟨hr, hfar, hsm⟩ := hslope α hα hαε
  have hK₄ : 4 ≤ K := (le_max_left _ _).trans hK
  refine ⟨fun x hx ↦ lt_norm_of_mem_rayGeomPacket hα hr.L_pos hK₄ hx, fun Cp y v hy t ht ↦ ?_,
    fun x hx hxa hxp hreg v hv hn hnV ↦ ?_⟩
  · obtain ⟨hγ, hone⟩ := rayGeomControlled_of_box hlo hhi hy
    have h := htan α hα (hαε.trans (pow_le_pow_of_le_one hε₀.le hε₁.le (by norm_num))) L K
      hr.L_pos hr.L_le hr.core ((le_max_right _ _).trans hK) hdata hδ hγ t ht (hone t)
    rwa [pathCosine_torusRayFiberScale S _ (inv_pos.mpr hlo)] at h
  · obtain ⟨hp, hxR, hζ⟩ := vanishCloseTorusBox_base hlo hx
    have hxp' : 2 < rayGeomKappa α L x.2.1 := not_le.mp hxp
    have hκ : rayGeomKappa α L x.2.1 ∈ Icc (2 : ℝ) K :=
      ⟨hxp'.le, (interiorSimilarityRadius_le_iff hα hr.L_pos hr.K_nonneg x.2.1).1 hxa⟩
    have hk : 0 < S.k x := by
      obtain ⟨x', hx', rfl⟩ := hx
      rw [S.k_logFaceRayToTorus_box hlo hx']
      exact hlo.trans_le (vanishCloseRayBox_magnitude hx').1
    exact hdata.outer_slope hr hδ hv hfar hsm hp hxR hκ hk hreg hn hnV

end NLW

module

public import NLW.Acoustic.OuterPhaseLayerMap
public import NLW.Acoustic.OuterPhaseExpandLayer
public import NLW.Acoustic.SeedInnerReference
import NLW.Acoustic.SeedInnerExtend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The layer in the transition of the phase

Theorem 2 (Section 6.4) and Proposition 4.3. Along an orbit of the clock the layer potential of the
transition approximation is, near every point of the sphere with a height in the logarithmic
interval, of the form `ε⁴ h(ε⁻² κ + b₀, m q + e)`. The first two derivatives of `h` are bounded in
terms of the bounds of the traces, the linear map `m` costs a factor `ε⁻¹`, and twice the second
derivative of `h` in the first variable is `u₀ / (Γ + u₀)` up to a small number, where `u₀` is the
function `R̂₀` of (4.11).
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Tan" => (ℝ × ℝ) × (ℝ × ℝ)
local notation "Profile" => ℝ × ℝ × Space
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Seed" => Angles × ℝ × Space

namespace SeedTaperTraces

variable {ι K : Type*} {S : SeedTaperAtlas ι K} {T : SeedTaperTraces S} {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi}
  {hε₀ : ε₀ < 1}

local notation "𝔸" => SeedTaperAtlas.layer S M hi ε₀ hM hhi hε₀
local notation "𝕂" => {k // S.eps (S.base k) ≤ ε₀}

/-- Every height of the interval is attained on the graph over a given position and given angles, by the
intermediate value theorem, at a radius which is at least two inside of the logarithmic interval. -/
private theorem Small.exists_radius (hs : T.Small M hi ε₀ hM hhi hε₀) {k : 𝕂} {y : ℝ × ℝ} (hy : y ∈ (𝔸).disk k)
    (α : Angles) {X ρ : ℝ} (hX : 0 ≤ X) (hrise : ∀ q ∈ (𝔸).dom k, |T.rise ε₀ k q + q.1.1| ≤ X)
    (h₁ : -(hi - 2 - X) ≤ ρ) (h₂ : ρ ≤ M * Real.log (S.eps (S.base k.1))⁻¹ - 1 - X) :
    ∃ r : ℝ, ((r, y), α) ∈ (𝔸).dom k ∧ (𝔸).lo k + 2 ≤ r ∧ r ≤ hi - 2 ∧ T.rise ε₀ k ((r, y), α) = ρ := by
  have hlo : (𝔸).lo k = -M * Real.log (S.eps (S.base k.1))⁻¹ - 1 := rfl
  set r₁ := (𝔸).lo k + 2 with hr₁
  set r₂ := hi - 2 with hr₂
  have hr₁₂ : r₁ ≤ r₂ := by linarith only [h₁, h₂, hX, hr₁, hr₂, hlo]
  have hline {r : ℝ} (hr : r ∈ Icc r₁ r₂) : (((r, y), α) : Lift) ∈ (𝔸).dom k :=
    ⟨⟨⟨by linarith only [hr.1, hr₁], show r < hi by linarith only [hr.2, hr₂]⟩, hy⟩, mem_univ _⟩
  have hcont : ContinuousOn (fun r : ℝ ↦ T.rise ε₀ k ((r, y), α)) (Icc r₁ r₂) :=
    (hs.graph.rise_good.reg.smooth k).continuousOn.comp (f := fun r : ℝ ↦ (((r, y), α) : Lift))
      (by fun_prop) fun r hr ↦ hline hr
  have hmem : ρ ∈ Icc (T.rise ε₀ k ((r₂, y), α)) (T.rise ε₀ k ((r₁, y), α)) := by
    have k₁ : T.rise ε₀ k ((r₂, y), α) + r₂ ≤ X := (abs_le.mp (hrise _ (hline (right_mem_Icc.mpr hr₁₂)))).2
    have k₂ : -X ≤ T.rise ε₀ k ((r₁, y), α) + r₁ := (abs_le.mp (hrise _ (hline (left_mem_Icc.mpr hr₁₂)))).1
    constructor
    · linarith only [k₁, h₁, hr₂]
    · linarith only [k₂, h₂, hr₁, hlo]
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc' hr₁₂ hcont hmem
  exact ⟨r, hline hr, hr.1, hr.2, he⟩

/-- **The layer in the form of the transition theorems.** Let `T` be traces at `κ = 1` with the bounds `BB`
and `c > 0` of `SeedInnerBounds`, with the smallness `hs` on the logarithmic interval from
`-M log (1 / ε) - 1` to `hi`, let `w` be in the algebra and `0 < τ ≤ 1`. For all small `ε`, depending on all
of these and on `Ω`, for all angles, all points `n` of the sphere and all `κ` with
`-(hi - 2 - X) ≤ (κ - 1) / ε² ≤ M log (1 / ε) - 1 - X`, `X = 2 |BB 0| + 1`: along the orbit of the clock with
the rate `ε⁻¹ Ω` and at the unit directions near the point, the layer potential `seedInnerLayer` is
`ε⁴ h(ε⁻² κ + b₀, m q + e)`, where

* the first two derivatives of `h` at the image of the point are at most `outerPhaseLayerConst BB c hi`;
* `‖m (t, r, J⁻¹ v)‖ ≤ c₁ ε⁻¹ (|t| + |r| + ‖v‖)`, `c₁ = 1 + ‖Ω‖ + |s|`, with the shear `s` of the charts and
  the radius `J`;
* twice the second derivative of `h` in the first variable is within `τ` of `u₀ / (Γ + u₀)`, for numbers `Γ ≥ c` and
  `0 < u₀ ≤ exp (|hi| / c)`.

The angles of `seedInnerLayer` have the period one, so that they are divided by `2 π`. -/
theorem Small.exists_outerPhaseLayer (hs : T.Small M hi ε₀ hM hhi hε₀)
    {w : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ} (hw : (𝔸).Good w) {BB : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hT : T.SeedInnerBounds BB c) (Ω : Angles) {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1) :
    ∃ ε₁ > (0 : ℝ), ∀ i : {i // S.eps i ≤ ε₀}, S.eps i.1 ≤ ε₁ → ∀ (θ : Angles) (κ : ℝ) (n : UnitSphere),
      -(hi - 2 - (2 * |BB 0| + 1)) ≤ (S.eps i.1 ^ 2)⁻¹ * (κ - 1) →
      (S.eps i.1 ^ 2)⁻¹ * (κ - 1) ≤ M * Real.log (S.eps i.1)⁻¹ - 1 - (2 * |BB 0| + 1) →
      ∃ (h : ℝ × Tan → ℝ) (m : Profile →L[ℝ] Tan) (b₀ : ℝ) (e : Tan) (Γ u₀ : ℝ),
        let z : ℝ × Tan := ((S.eps i.1 ^ 2)⁻¹ * κ + b₀, m (0, κ, (n : Space)) + e)
        OuterPhaseExpandTwo (outerPhaseLayerConst BB c hi) h z ∧
        (∀ (t r : ℝ) (v : Space), ‖m (t, r, (S.radius i.1)⁻¹ • v)‖ ≤
          (1 + ‖Ω‖ + |S.shear|) * (S.eps i.1)⁻¹ * (|t| + |r| + ‖v‖)) ∧
        (c ≤ Γ ∧ 0 < u₀ ∧ u₀ ≤ Real.exp (|hi| / c)) ∧
        |2 * fderiv ℝ (fderiv ℝ h) z (1, 0) (1, 0) - u₀ / (Γ + u₀)| ≤ τ ∧
        ∀ᶠ q : Profile in 𝓝 (0, κ, (n : Space)), ‖q.2.2‖ = 1 →
          rayGeomSlice ((S.eps i.1)⁻¹ • Ω) θ (fun x : Seed ↦
            hs.graph.seedInnerLayer hs.speed_le hw i (x.2.1, ((2 * Real.pi)⁻¹ • x.1, x.2.2))) q =
              outerPhaseExpandLayer (S.eps i.1) h m b₀ e q := by
  obtain ⟨e₁, he₁, h₁⟩ := hs.exists_outerPhaseLayer_two hw hc hT hτ hτ₁
  obtain ⟨e₂, he₂, h₂⟩ := hs.exists_outerPhaseLayer_rise hT
  refine ⟨min e₁ e₂, lt_min he₁ he₂, ?_⟩
  intro i hi' θ κ n hκ₁ hκ₂
  have he := S.eps_pos i.1
  have hJ : 0 < S.radius i.1 := S.radius_pos i.1
  -- The chart.
  obtain ⟨k, hk, hc₁, hc₂⟩ := (𝔸).cover i n
  subst hk
  let ε := S.eps (S.base k.1)
  let J := S.radius (S.base k.1)
  let p := (𝔸).center k
  set y : ℝ × ℝ := frameProjection p (J • (n : Space)) with hy
  set α : Angles := θ + (S.shear / ε) • y with hα
  -- The point of the graph.
  obtain ⟨r, hQm, hr₁, hr₂, hrρ⟩ := hs.exists_radius (y := y) hc₂ α (by positivity)
    (fun q hq ↦ (h₂ k (hi'.trans (min_le_right _ _)) q hq).2.2) hκ₁ hκ₂
  set Q : Lift := ((r, y), α) with hQ
  let m := outerPhaseLayerMap ε J S.shear Ω p
  have hx : outerPhaseLayerPoint ε ((ε ^ 2)⁻¹ * κ + -(ε ^ 2)⁻¹, m (0, κ, (n : Space)) + (0, θ)) =
      seedTaperGraphMap (T.rise ε₀ k) Q := by
    refine (outerPhaseLayerPoint_map he.ne' J S.shear Ω θ p (0, κ, (n : Space))).trans
      (Prod.ext (Prod.ext hrρ.symm rfl) ?_)
    change (0 : ℝ) • (ε⁻¹ • Ω) + θ + (S.shear / ε) • y = θ + (S.shear / ε) • y
    rw [zero_smul, zero_add]
  obtain ⟨a₁, a₂, a₃⟩ := h₁ k (hi'.trans (min_le_left _ _)) Q hQm _ hx
  refine ⟨hs.graph.outerPhaseLayerFun w k, m, -(ε ^ 2)⁻¹, (0, θ), hs.coeff.gap k Q, hs.coeff.root k Q, a₁,
    fun t r v ↦ norm_outerPhaseLayerMap_le he hJ.ne' S.shear Ω p t r v, a₂, a₃, ?_⟩
  -- The layer potential near the point.
  have hε₂ : ε ^ 2 ≠ 0 := (pow_pos he 2).ne'
  have hκh : 1 + ε ^ 2 * T.rise ε₀ k Q = κ := by
    rw [hrρ]
    change 1 + ε ^ 2 * ((ε ^ 2)⁻¹ * (κ - 1)) = κ
    rw [mul_inv_cancel_left₀ hε₂, add_sub_cancel]
  have hmap : hs.graph.map k Q = ((κ, y), α) := by
    change (((1 + ε ^ 2 * T.rise ε₀ k Q, y), α) : Lift) = _
    rw [hκh]
  have hext := SeedTaperGraph.seedInnerExt_eventuallyEq (g := hs.graph) hs.speed_le hw hQm
    (by
      rw [← (𝔸).lo_eq]
      change (𝔸).lo k + 3 / 2 < r
      linarith only [hr₁])
    (by
      change r < hi - 3 / 2
      linarith only [hr₂])
  rw [hmap] at hext
  let Z : Profile → Lift := fun q ↦ ((q.2.1, frameProjection p (J • q.2.2)),
    q.1 • (ε⁻¹ • Ω) + θ + (S.shear / ε) • frameProjection p (J • q.2.2))
  have hZ : ContinuousAt Z (0, κ, (n : Space)) := by
    have k₁ : Continuous fun q : Profile ↦ frameProjection p (J • q.2.2) :=
      (lipschitzWith_frameProjection p).continuous.comp (by fun_prop)
    have k₂ : Continuous fun q : Profile ↦ (S.shear / ε) • frameProjection p (J • q.2.2) := by fun_prop
    have k₃ : Continuous fun q : Profile ↦ q.1 • (ε⁻¹ • Ω) + θ := by fun_prop
    exact ((continuous_snd.fst.prodMk k₁).prodMk (k₃.add k₂)).continuousAt
  have hZ₀ : Z (0, κ, (n : Space)) = ((κ, y), α) := by
    refine Prod.ext rfl ?_
    change (0 : ℝ) • (ε⁻¹ • Ω) + θ + (S.shear / ε) • y = _
    rw [zero_smul, zero_add]
  have hdisk : ∀ᶠ q : Profile in 𝓝 (0, κ, (n : Space)), (Z q).1.2 ∈ (𝔸).disk k := by
    refine (continuous_fst.snd.continuousAt.comp hZ).eventually (((𝔸).disk_open k).mem_nhds ?_)
    change (Z (0, κ, (n : Space))).1.2 ∈ _
    rw [hZ₀]
    exact hc₂
  have hhemi : ∀ᶠ q : Profile in 𝓝 (0, κ, (n : Space)), ‖q.2.2‖ = 1 → J • q.2.2 ∈ frameChartHemisphere p J := by
    have k₁ : ContinuousAt (fun q : Profile ↦ inner ℝ (J • q.2.2) (p : Space)) (0, κ, (n : Space)) := by fun_prop
    filter_upwards [k₁.eventually (lt_mem_nhds (mem_frameChartHemisphere_iff.mp hc₁).2)] with q k₂ hq
    refine mem_frameChartHemisphere_iff.mpr ⟨?_, k₂⟩
    rw [norm_smul, hq, mul_one, Real.norm_eq_abs]
    exact abs_of_pos hJ
  have hcong : ∀ᶠ q : Profile in 𝓝 (0, κ, (n : Space)), hs.graph.seedInnerExt w k (Z q) =
      hs.graph.outerChartLayerExt w k (Z q) := by
    rw [← hZ₀] at hext
    exact hZ.eventually hext
  filter_upwards [hdisk, hhemi, hcong] with q k₁ k₂ k₃ hq₁
  have hq₀ : q.2.2 ≠ 0 := norm_ne_zero_iff.mp (hq₁.trans_ne one_ne_zero)
  have hnorm : (sphereNormalize q.2.2 : Space) = q.2.2 := by
    rw [coe_sphereNormalize_of_ne_zero hq₀, hq₁, inv_one, one_smul]
  have hpos : (𝔸).coverPosition k q.2.2 = frameProjection p (J • q.2.2) := by
    rw [SeedTaperAtlas.coverPosition, hnorm]
    rfl
  let z' : Phys := (q.2.1, ((2 * Real.pi)⁻¹ • (q.1 • (ε⁻¹ • Ω) + θ), q.2.2))
  have hz' : z' ∈ (𝔸).seedInnerDom k univ := by
    refine ⟨mem_univ _, hq₀, ?_, ?_⟩
    · change J • (sphereNormalize q.2.2 : Space) ∈ _
      rw [hnorm]
      exact k₂ hq₁
    · change (𝔸).coverPosition k q.2.2 ∈ _
      rw [hpos]
      exact k₁
  have hchart : (𝔸).seedInnerChart k z' = Z q := by
    refine Prod.ext (Prod.ext rfl hpos) ?_
    change (2 * Real.pi) • ((2 * Real.pi)⁻¹ • (q.1 • (ε⁻¹ • Ω) + θ)) + (S.shear / ε) • (𝔸).coverPosition k q.2.2 = _
    rw [smul_inv_smul₀ (by positivity), hpos]
  have hval := (hs.graph.seedInnerLayer_spec hs.speed_le hw ((𝔸).base k)).2.2 k rfl z' hz' hq₁
  refine hval.trans ?_
  rw [hchart, k₃]
  refine (hs.graph.outerChartLayerExt_eq_outerPhaseLayerLift w hs.speed_le k₁ _).trans ?_
  change ε ^ 4 * hs.graph.outerPhaseLayerLift w k _ = ε ^ 4 * hs.graph.outerPhaseLayerLift w k _
  exact congrArg (fun x ↦ ε ^ 4 * hs.graph.outerPhaseLayerLift w k x)
    (outerPhaseLayerPoint_map he.ne' J S.shear Ω θ p q).symm

end SeedTaperTraces

end NLW

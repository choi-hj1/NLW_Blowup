module

public import NLW.Radial.JoinedConeRemainder
public import NLW.Radial.JoinedMiddleHarmonics
public import NLW.Angular.InwardRadialTaper

import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Smooth chart map and compact taper for the joined incident slab

Constructs the explicit affine chart map and the compact real spatial taper for the amplitudes in
Lemma 6.2, built from the left transition at scale `ε^(1/8)`, `inwardRadialCutoff` at outer radius
`K`, and a smooth compactly supported transverse bump. Establishes support strictly inside the
incident slab, uniform scaled derivative jets of all orders with explicit powers of the parameters,
and direct instantiations matching `exists_joinedIncidentMiddleHarmonic_bounds` and
`exists_joinedConeAmplitude_jets`.
-/

public section

open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace Topology

namespace NLW

section Helpers

private noncomputable def joinedIncidentCoordCLM (i : Fin 3) : Space →L[ℝ] ℝ :=
  innerSL ℝ (EuclideanSpace.single i (1 : ℝ))

private theorem joinedIncidentCoordCLM_apply (i : Fin 3) (y : Space) :
    joinedIncidentCoordCLM i y = y i := by
  change inner ℝ (EuclideanSpace.single i (1 : ℝ)) y = y.ofLp i
  simp [EuclideanSpace.inner_single_left]

private theorem norm_joinedIncidentCoordCLM_le (i : Fin 3) :
    ‖joinedIncidentCoordCLM i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro y
  rw [joinedIncidentCoordCLM_apply, Real.norm_eq_abs, one_mul]
  exact PiLp.norm_apply_le y i

private noncomputable def joinedIncidentAffine {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (M : Space →L[ℝ] F) (c : F) : Space →ᴬ[ℝ] F where
  toFun y := M y + c
  linear := M.toLinearMap
  map_vadd' p v := by
    change M (v + p) + c = M v + (M p + c)
    rw [map_add, add_assoc]
  cont := M.continuous.add continuous_const

private theorem joinedIncidentAffine_apply {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (M : Space →L[ℝ] F) (c : F) (y : Space) :
    joinedIncidentAffine M c y = M y + c := rfl

private theorem joinedIncidentAffine_contLinear {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (M : Space →L[ℝ] F) (c : F) :
    (joinedIncidentAffine M c).contLinear = M := by
  ext y
  rfl

private theorem iteratedFDerivWithin_eq_of_joinedIncidentTaper_mem_nhds
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} {s : Set E}
    (hs : s ∈ 𝓝 x) (n : ℕ) :
    iteratedFDerivWithin ℝ n f s x = iteratedFDeriv ℝ n f x := by
  simpa only [univ_inter, iteratedFDerivWithin_univ] using
    (iteratedFDerivWithin_inter (𝕜 := ℝ) (s := (univ : Set E)) (f := f) (n := n) hs)

private theorem isCompact_joinedIncident_box (lo hi : Fin 3 → ℝ) :
    IsCompact {y : Space | ∀ i : Fin 3, y i ∈ Icc (lo i) (hi i)} := by
  let e := (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph
  have he : {y : Space | ∀ i : Fin 3, y i ∈ Icc (lo i) (hi i)} =
      e ⁻¹' Set.univ.pi (fun i => Icc (lo i) (hi i)) := by
    ext y
    exact ⟨fun h i _ => h i, fun h i => h i (mem_univ i)⟩
  rw [he]
  exact e.isCompact_preimage.mpr (isCompact_univ_pi fun _ => isCompact_Icc)

end Helpers

section BumpAndTaper

/-- Smooth unit bump in one real variable, equal to `1` on `[-1, 1]` and
vanishing outside `(-√2, √2)`. -/
@[expose] noncomputable def joinedIncidentUnitBump (t : ℝ) : ℝ :=
  Real.smoothTransition (2 - t ^ 2)

theorem contDiff_joinedIncidentUnitBump : ContDiff ℝ ∞ joinedIncidentUnitBump :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

theorem joinedIncidentUnitBump_mem_Icc (t : ℝ) :
    joinedIncidentUnitBump t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem joinedIncidentUnitBump_eq_one {t : ℝ} (ht : |t| ≤ 1) :
    joinedIncidentUnitBump t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have h : t ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith only [abs_nonneg t, ht]
  linarith only [h]

theorem joinedIncidentUnitBump_eq_zero {t : ℝ} (ht : 2 ≤ |t|) :
    joinedIncidentUnitBump t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have h : 4 ≤ t ^ 2 := by
    rw [← sq_abs]
    nlinarith only [ht]
  linarith only [h]

theorem hasCompactSupport_joinedIncidentUnitBump :
    HasCompactSupport joinedIncidentUnitBump := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) ?_
  intro t ht
  by_contra hmem
  have habs : 2 ≤ |t| := by
    rw [mem_Icc, not_and_or] at hmem
    rcases hmem with hl | hr
    · rw [abs_of_neg (by linarith only [hl])]
      linarith only [hl]
    · rw [abs_of_nonneg (by linarith only [hr])]
      linarith only [hr]
  exact ht (joinedIncidentUnitBump_eq_zero habs)

/-- The left transition (the cutoff `χ` of Lemma 5.1) in the fast radial coordinate `x`, matching
the formula of `joinedPrincipalTransition` at all smoothness orders. -/
@[expose] noncomputable def joinedIncidentLeftTransition (ε x : ℝ) : ℝ :=
  Real.smoothTransition ((1 + ε * x - (1 - ε ^ (1 / 8 : ℝ))) / (ε ^ (1 / 8 : ℝ) / 2))

theorem contDiff_joinedIncidentLeftTransition (ε : ℝ) :
    ContDiff ℝ ∞ (joinedIncidentLeftTransition ε) :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_const.add (contDiff_const.mul contDiff_id)).sub contDiff_const).div_const _)

/-- The radial envelope for Lemma 6.2 on the fast radial coordinate `x`: the product of the left
transition at scale `ε^(1/8)` and the right taper `inwardRadialCutoff` at outer radius `K`. -/
@[expose] noncomputable def joinedIncidentRadialEnvelope (ε K x : ℝ) : ℝ :=
  joinedIncidentLeftTransition ε x * inwardRadialCutoff ((1 + ε * x) / K)

theorem contDiff_joinedIncidentRadialEnvelope (ε K : ℝ) :
    ContDiff ℝ ∞ (joinedIncidentRadialEnvelope ε K) :=
  (contDiff_joinedIncidentLeftTransition ε).mul
    (contDiff_inwardRadialCutoff.comp
      ((contDiff_const.add (contDiff_const.mul contDiff_id)).div_const K))

theorem joinedIncidentRadialEnvelope_mem_Icc (ε K x : ℝ) :
    joinedIncidentRadialEnvelope ε K x ∈ Icc (0 : ℝ) 1 := by
  have h₁ : joinedIncidentLeftTransition ε x ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have h₂ : inwardRadialCutoff ((1 + ε * x) / K) ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  exact ⟨mul_nonneg h₁.1 h₂.1, (mul_le_mul h₁.2 h₂.2 h₂.1 zero_le_one).trans_eq (one_mul 1)⟩

theorem joinedIncidentRadialEnvelope_eq_zero_left {ε K x : ℝ}
    (hε : 0 < ε) (hx : 1 + ε * x ≤ 1 - ε ^ (1 / 8 : ℝ)) :
    joinedIncidentRadialEnvelope ε K x = 0 := by
  have hd : 0 ≤ ε ^ (1 / 8 : ℝ) / 2 :=
    div_nonneg (Real.rpow_nonneg hε.le _) (by norm_num)
  rw [joinedIncidentRadialEnvelope, joinedIncidentLeftTransition,
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hd),
    zero_mul]

theorem joinedIncidentRadialEnvelope_eq_zero_right {ε K x : ℝ}
    (hK : 0 < K) (hx : K / 2 ≤ 1 + ε * x) :
    joinedIncidentRadialEnvelope ε K x = 0 := by
  rw [joinedIncidentRadialEnvelope,
    inwardRadialCutoff_eq_zero ((le_div_iff₀ hK).2 (by linarith only [hx])), mul_zero]

theorem joinedIncidentRadialEnvelope_eq_one {ε K x : ℝ}
    (hε : 0 < ε) (hK : 0 < K)
    (hl : 1 - ε ^ (1 / 8 : ℝ) / 2 ≤ 1 + ε * x) (hr : 1 + ε * x ≤ K / 4) :
    joinedIncidentRadialEnvelope ε K x = 1 := by
  have hd : 0 < ε ^ (1 / 8 : ℝ) / 2 := div_pos (Real.rpow_pos_of_pos hε _) (by norm_num)
  have h₁ : joinedIncidentLeftTransition ε x = 1 := by
    rw [joinedIncidentLeftTransition]
    exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ hd).2 (by linarith only [hl]))
  have h₂ : inwardRadialCutoff ((1 + ε * x) / K) = 1 :=
    inwardRadialCutoff_eq_one ((div_le_iff₀ hK).2 (by linarith only [hr]))
  rw [joinedIncidentRadialEnvelope, h₁, h₂, mul_one]

/-- The compact real spatial taper for Lemma 6.2 on a chart: the radial envelope in `y 2` multiplied
by compact transverse bumps scaled by `η` around `center`. -/
@[expose] noncomputable def joinedIncidentSlabTaper (ε K η : ℝ) (center y : Space) : ℝ :=
  joinedIncidentRadialEnvelope ε K (y 2) *
    (joinedIncidentUnitBump (η * (y 0 - center 0)) *
      joinedIncidentUnitBump (η * (y 1 - center 1)))

theorem contDiff_joinedIncidentSlabTaper (ε K η : ℝ) (center : Space) :
    ContDiff ℝ ∞ (joinedIncidentSlabTaper ε K η center) := by
  have hc (i : Fin 3) : ContDiff ℝ ∞ (fun y : Space => y i) := by
    have he : (fun y : Space => y i) = joinedIncidentCoordCLM i :=
      funext fun y => (joinedIncidentCoordCLM_apply i y).symm
    rw [he]
    exact (joinedIncidentCoordCLM i).contDiff
  refine ((contDiff_joinedIncidentRadialEnvelope ε K).comp (hc 2)).mul ?_
  exact (contDiff_joinedIncidentUnitBump.comp
      (contDiff_const.mul ((hc 0).sub contDiff_const))).mul
    (contDiff_joinedIncidentUnitBump.comp
      (contDiff_const.mul ((hc 1).sub contDiff_const)))

theorem joinedIncidentSlabTaper_mem_Icc (ε K η : ℝ) (center y : Space) :
    joinedIncidentSlabTaper ε K η center y ∈ Icc (0 : ℝ) 1 := by
  have h₀ := joinedIncidentRadialEnvelope_mem_Icc ε K (y 2)
  have h₁ := joinedIncidentUnitBump_mem_Icc (η * (y 0 - center 0))
  have h₂ := joinedIncidentUnitBump_mem_Icc (η * (y 1 - center 1))
  have h₁₂ : joinedIncidentUnitBump (η * (y 0 - center 0)) *
      joinedIncidentUnitBump (η * (y 1 - center 1)) ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg h₁.1 h₂.1, (mul_le_mul h₁.2 h₂.2 h₂.1 zero_le_one).trans_eq (one_mul 1)⟩
  exact ⟨mul_nonneg h₀.1 h₁₂.1, (mul_le_mul h₀.2 h₁₂.2 h₁₂.1 zero_le_one).trans_eq (one_mul 1)⟩

theorem abs_joinedIncidentSlabTaper_le_one (ε K η : ℝ) (center y : Space) :
    |joinedIncidentSlabTaper ε K η center y| ≤ 1 := by
  have h := joinedIncidentSlabTaper_mem_Icc ε K η center y
  rw [abs_of_nonneg h.1]
  exact h.2

theorem joinedIncidentSlabTaper_eq_one {ε K η : ℝ} {center y : Space}
    (hε : 0 < ε) (hK : 0 < K)
    (hl : 1 - ε ^ (1 / 8 : ℝ) / 2 ≤ 1 + ε * y 2) (hr : 1 + ε * y 2 ≤ K / 4)
    (h₀ : |η * (y 0 - center 0)| ≤ 1) (h₁ : |η * (y 1 - center 1)| ≤ 1) :
    joinedIncidentSlabTaper ε K η center y = 1 := by
  rw [joinedIncidentSlabTaper, joinedIncidentRadialEnvelope_eq_one hε hK hl hr,
    joinedIncidentUnitBump_eq_one h₀, joinedIncidentUnitBump_eq_one h₁, mul_one, mul_one]

/-- Lemma 6.2: the spatial taper has compact support contained in an explicit coordinate box
determined by `ε`, `K`, `η`, and `center`. -/
theorem hasCompactSupport_joinedIncidentSlabTaper {ε K η : ℝ}
    (hε : 0 < ε) (hK : 0 < K) (hη : 0 < η) (center : Space) :
    HasCompactSupport (joinedIncidentSlabTaper ε K η center) := by
  let lo : Fin 3 → ℝ := ![center 0 - 2 / η, center 1 - 2 / η, -(ε ^ (1 / 8 : ℝ) / ε)]
  let hi : Fin 3 → ℝ := ![center 0 + 2 / η, center 1 + 2 / η, (K / 2 - 1) / ε]
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_joinedIncident_box lo hi) ?_
  intro y hy i
  have hne : joinedIncidentSlabTaper ε K η center y ≠ 0 := hy
  have htrans (j : Fin 3) (hj : |η * (y j - center j)| < 2) :
      y j ∈ Icc (center j - 2 / η) (center j + 2 / η) := by
    have hsub : |y j - center j| < 2 / η := by
      rw [abs_mul, abs_of_pos hη] at hj
      exact (lt_div_iff₀' hη).2 hj
    rw [abs_lt] at hsub
    exact ⟨by linarith only [hsub.1], by linarith only [hsub.2]⟩
  fin_cases i
  · change y 0 ∈ Icc (center 0 - 2 / η) (center 0 + 2 / η)
    apply htrans 0
    by_contra hge
    exact hne (by simp [joinedIncidentSlabTaper, joinedIncidentUnitBump_eq_zero (le_of_not_gt hge)])
  · change y 1 ∈ Icc (center 1 - 2 / η) (center 1 + 2 / η)
    apply htrans 1
    by_contra hge
    exact hne (by simp [joinedIncidentSlabTaper, joinedIncidentUnitBump_eq_zero (le_of_not_gt hge)])
  · change y 2 ∈ Icc (-(ε ^ (1 / 8 : ℝ) / ε)) ((K / 2 - 1) / ε)
    constructor
    · by_contra hlt
      push Not at hlt
      have hx : 1 + ε * y 2 ≤ 1 - ε ^ (1 / 8 : ℝ) := by
        have hmul : ε * y 2 < -ε ^ (1 / 8 : ℝ) := by
          have := (mul_lt_mul_iff_of_pos_left hε).2 hlt
          field_simp [hε.ne'] at this
          linarith only [this]
        linarith only [hmul]
      exact hne (by simp [joinedIncidentSlabTaper,
        joinedIncidentRadialEnvelope_eq_zero_left hε hx])
    · by_contra hgt
      push Not at hgt
      have hx : K / 2 ≤ 1 + ε * y 2 := by
        have hmul : K / 2 - 1 < ε * y 2 := by
          have := (div_lt_iff₀ hε).1 hgt
          linarith only [this]
        linarith only [hmul]
      exact hne (by simp [joinedIncidentSlabTaper,
        joinedIncidentRadialEnvelope_eq_zero_right hK hx])

/-- On the topological support of the taper for Lemma 6.2, the scaled radius lies inside `[1 -
ε^(1/8), K / 2]`. -/
theorem tsupport_joinedIncidentSlabTaper_subset_slab {ε K η : ℝ}
    (hε : 0 < ε) (hK : 0 < K) (center : Space) :
    ∀ y ∈ tsupport (joinedIncidentSlabTaper ε K η center),
      1 - ε ^ (1 / 8 : ℝ) ≤ 1 + ε * y 2 ∧ 1 + ε * y 2 ≤ K / 2 := by
  have hc : Continuous (fun y : Space => 1 + ε * y 2) :=
    continuous_const.add (continuous_const.mul
      ((joinedIncidentCoordCLM 2).continuous.congr (joinedIncidentCoordCLM_apply 2)))
  have hclosed : IsClosed {y : Space | 1 - ε ^ (1 / 8 : ℝ) ≤ 1 + ε * y 2 ∧ 1 + ε * y 2 ≤ K / 2} :=
    (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
  have hsub : Function.support (joinedIncidentSlabTaper ε K η center) ⊆
      {y : Space | 1 - ε ^ (1 / 8 : ℝ) ≤ 1 + ε * y 2 ∧ 1 + ε * y 2 ≤ K / 2} := by
    intro y hy
    constructor
    · by_contra hlt
      exact hy (by simp [joinedIncidentSlabTaper,
        joinedIncidentRadialEnvelope_eq_zero_left hε (le_of_not_ge hlt)])
    · by_contra hgt
      exact hy (by simp [joinedIncidentSlabTaper,
        joinedIncidentRadialEnvelope_eq_zero_right hK (le_of_not_ge hgt)])
  exact closure_minimal hsub hclosed

end BumpAndTaper

section ChartMap

/-- The affine chart map for Lemma 6.2, sending fast chart coordinates `y : Space` to slow profile
coordinates: radius `1 + ε * y 2` and transverse coordinates `u₀ + ρ • (y 0 - center 0, y 1 - center
1)`. -/
noncomputable def joinedIncidentChartMap (ε ρ : ℝ) (center : Space) (u₀ : ℝ × ℝ) :
    Space →ᴬ[ℝ] ProfilePoint :=
  let M : Space →L[ℝ] ProfilePoint :=
    (ε • joinedIncidentCoordCLM 2).prod
      ((ρ • joinedIncidentCoordCLM 0).prod (ρ • joinedIncidentCoordCLM 1))
  joinedIncidentAffine M (1, (u₀.1 - ρ * center 0, u₀.2 - ρ * center 1))

theorem joinedIncidentChartMap_apply (ε ρ : ℝ) (center : Space) (u₀ : ℝ × ℝ) (y : Space) :
    joinedIncidentChartMap ε ρ center u₀ y =
      (1 + ε * y 2, (u₀.1 + ρ * (y 0 - center 0), u₀.2 + ρ * (y 1 - center 1))) := by
  simp only [joinedIncidentChartMap, joinedIncidentAffine_apply, ContinuousLinearMap.prod_apply,
    smul_apply, smul_eq_mul, joinedIncidentCoordCLM_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change ε * y 2 + 1 = 1 + ε * y 2; ring
  · change ρ * y 0 + (u₀.1 - ρ * center 0) = u₀.1 + ρ * (y 0 - center 0); ring
  · change ρ * y 1 + (u₀.2 - ρ * center 1) = u₀.2 + ρ * (y 1 - center 1); ring

theorem joinedIncidentChartMap_fst (ε ρ : ℝ) (center : Space) (u₀ : ℝ × ℝ) (y : Space) :
    (joinedIncidentChartMap ε ρ center u₀ y).1 = 1 + ε * y 2 := by
  rw [joinedIncidentChartMap_apply]

theorem contDiff_joinedIncidentChartMap (ε ρ : ℝ) (center : Space) (u₀ : ℝ × ℝ) :
    ContDiff ℝ ∞ (joinedIncidentChartMap ε ρ center u₀) := by
  let L := joinedIncidentChartMap ε ρ center u₀
  rw [L.decomp]
  exact L.contLinear.contDiff.add contDiff_const

theorem norm_joinedIncidentChartMap_contLinear_le (ε ρ : ℝ) (center : Space) (u₀ : ℝ × ℝ) :
    ‖(joinedIncidentChartMap ε ρ center u₀).contLinear‖ ≤ max |ε| |ρ| := by
  rw [joinedIncidentChartMap, joinedIncidentAffine_contLinear]
  apply ContinuousLinearMap.opNorm_le_bound _ (le_trans (abs_nonneg ε) (le_max_left _ _))
  intro y
  have hcoord (i : Fin 3) : |y i| ≤ ‖y‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i
  have hmul (c : ℝ) (i : Fin 3) (h : |c * y i| ≤ max |ε| |ρ| * ‖y‖) :
      ‖(c • joinedIncidentCoordCLM i) y‖ ≤ max |ε| |ρ| * ‖y‖ := by
    simpa only [smul_apply, smul_eq_mul, joinedIncidentCoordCLM_apply, Real.norm_eq_abs] using h
  change max ‖(ε • joinedIncidentCoordCLM 2) y‖
    (max ‖(ρ • joinedIncidentCoordCLM 0) y‖ ‖(ρ • joinedIncidentCoordCLM 1) y‖) ≤ _
  refine max_le (hmul ε 2 ?_) (max_le (hmul ρ 0 ?_) (hmul ρ 1 ?_))
  · rw [abs_mul]
    exact mul_le_mul (le_max_left _ _) (hcoord 2) (abs_nonneg _)
      (le_trans (abs_nonneg ε) (le_max_left _ _))
  · rw [abs_mul]
    exact mul_le_mul (le_max_right _ _) (hcoord 0) (abs_nonneg _)
      (le_trans (abs_nonneg ε) (le_max_left _ _))
  · rw [abs_mul]
    exact mul_le_mul (le_max_right _ _) (hcoord 1) (abs_nonneg _)
      (le_trans (abs_nonneg ε) (le_max_left _ _))

theorem norm_joinedIncidentChartMap_contLinear_le_rpow {ε ρ : ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) 1) (hρ : ρ ∈ Icc (0 : ℝ) (ε ^ (7 / 8 : ℝ)))
    (center : Space) (u₀ : ℝ × ℝ) :
    ‖(joinedIncidentChartMap ε ρ center u₀).contLinear‖ ≤ ε ^ (7 / 8 : ℝ) := by
  have hεp : ε ≤ ε ^ (7 / 8 : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2 (by norm_num : (7 / 8 : ℝ) ≤ 1)
  refine (norm_joinedIncidentChartMap_contLinear_le ε ρ center u₀).trans ?_
  rw [abs_of_pos hε.1, abs_of_nonneg hρ.1]
  exact max_le hεp hρ.2

/-- When `ε^(1/8) < δ`, the topological support of the taper for Lemma 6.2 is strictly inside the
incident slab `profileDomain (1 - δ)`. -/
theorem tsupport_joinedIncidentSlabTaper_mem_interior {ε K η ρ δ : ℝ}
    (hε : 0 < ε) (hK : 0 < K) (hδ : ε ^ (1 / 8 : ℝ) < δ)
    (center : Space) (u₀ : ℝ × ℝ) :
    let L := joinedIncidentChartMap ε ρ center u₀
    ∀ y ∈ tsupport (joinedIncidentSlabTaper ε K η center),
      1 - δ < (L y).1 ∧ L y ∈ interior (profileDomain (1 - δ)) := by
  intro L y hy
  have hlt : 1 - δ < (L y).1 := by
    rw [joinedIncidentChartMap_fst]
    linarith only [hδ, (tsupport_joinedIncidentSlabTaper_subset_slab hε hK center y hy).1]
  refine ⟨hlt, mem_interior_iff_mem_nhds.mpr ?_⟩
  exact mem_of_superset ((isOpen_lt continuous_const continuous_fst).mem_nhds hlt)
    (fun w hw => ⟨le_of_lt hw, mem_univ w.2⟩)

end ChartMap

section Jets

private theorem exists_bound_iteratedFDeriv_smoothTransition (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ j ≤ m, ∀ t : ℝ, ‖iteratedFDeriv ℝ j Real.smoothTransition t‖ ≤ C := by
  have hc : HasCompactSupport (fderiv ℝ Real.smoothTransition) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1)) ?_
    intro t ht
    by_contra hmem
    rw [mem_Icc, not_and_or] at hmem
    rcases hmem with hl | hr
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds (not_le.mp hl)] with s hs
        exact Real.smoothTransition.zero_of_nonpos hs.le
      exact ht (by rw [hev.fderiv_eq, fderiv_const_apply])
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds (not_le.mp hr)] with s hs
        exact Real.smoothTransition.one_of_one_le hs.le
      exact ht (by rw [hev.fderiv_eq, fderiv_const_apply])
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hf : ContDiff ℝ ∞ (fderiv ℝ Real.smoothTransition) :=
    hs.fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)
  obtain ⟨C₁, hC₁, hbound⟩ := HasCompactSupport.exists_bound_iteratedFDeriv hc hf m
  refine ⟨max 1 C₁, zero_le_one.trans (le_max_left _ _), ?_⟩
  intro j hj t
  cases j with
  | zero =>
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg t)]
    exact (Real.smoothTransition.le_one t).trans (le_max_left _ _)
  | succ i =>
    rw [← norm_iteratedFDeriv_fderiv]
    exact (hbound i (Nat.le_of_succ_le hj) t).trans (le_max_right _ _)

private theorem norm_iteratedFDeriv_comp_affine_le {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (T : Space →ᴬ[ℝ] ℝ) {C η : ℝ} (hC : 0 ≤ C)
    (hT : ‖T.contLinear‖ ≤ η) (n : ℕ) (hg_bound : ∀ t : ℝ, ‖iteratedFDeriv ℝ n g t‖ ≤ C)
    (y : Space) :
    ‖iteratedFDeriv ℝ n (g ∘ T) y‖ ≤ C * η ^ n := by
  have hgn : ContDiffOn ℝ (n : ℕ∞ω) g univ := (hg.of_le (by simp)).contDiffOn
  have h := (hgn.ftaylorSeriesWithin uniqueDiffOn_univ).comp_continuousAffineMap T
  have he := h.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := n) le_rfl uniqueDiffOn_univ (mem_univ y)
  simp only [preimage_univ] at he
  rw [iteratedFDerivWithin_eq_of_joinedIncidentTaper_mem_nhds univ_mem n] at he
  rw [← he]
  change ‖(iteratedFDerivWithin ℝ n g univ (T y)).compContinuousLinearMap (fun _ => T.contLinear)‖ ≤ _
  rw [iteratedFDerivWithin_eq_of_joinedIncidentTaper_mem_nhds univ_mem n]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ n g (T y)) (fun _ => T.contLinear)).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul (hg_bound (T y)) (pow_le_pow_left₀ (norm_nonneg _) hT n)
    (pow_nonneg (norm_nonneg _) n) hC

private theorem norm_iteratedFDeriv_mul_scaled {f g : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {A B η : ℝ} {m n : ℕ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hη : 0 ≤ η) (hn : n ≤ m)
    (hfb : ∀ j ≤ m, ∀ y, ‖iteratedFDeriv ℝ j f y‖ ≤ A * η ^ j)
    (hgb : ∀ j ≤ m, ∀ y, ‖iteratedFDeriv ℝ j g y‖ ≤ B * η ^ j) (y : Space) :
    ‖iteratedFDeriv ℝ n (fun x => f x * g x) y‖ ≤ ((2 : ℝ) ^ m * (A * B)) * η ^ n := by
  have h := norm_iteratedFDerivWithin_mul_le (hf.contDiffOn (s := univ)) (hg.contDiffOn (s := univ))
    uniqueDiffOn_univ (mem_univ y) (n := n) (by simp)
  simp_rw [iteratedFDerivWithin_eq_of_joinedIncidentTaper_mem_nhds univ_mem] at h
  refine h.trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * ((A * B) * η ^ n) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjn := Finset.mem_range_succ_iff.mp hj
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact (mul_le_mul (hfb j (hjn.trans hn) y) (hgb (n - j) ((Nat.sub_le _ _).trans hn) y)
        (norm_nonneg _) (mul_nonneg hA (pow_nonneg hη _))).trans_eq (by
          rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hjn])
    _ = (2 : ℝ) ^ n * (A * B) * η ^ n := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      ring
    _ ≤ ((2 : ℝ) ^ m * (A * B)) * η ^ n :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (mul_nonneg hA hB))
        (pow_nonneg hη n)

private theorem norm_iteratedFDeriv_ofReal_le {f : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (y : Space) :
    ‖iteratedFDeriv ℝ n (fun x => (f x : ℂ)) y‖ ≤ ‖iteratedFDeriv ℝ n f y‖ := by
  have hcomp : (fun x => (f x : ℂ)) = Complex.ofRealCLM ∘ f := rfl
  rw [hcomp, Complex.ofRealCLM.iteratedFDeriv_comp_left (hf.contDiffAt.of_le (by simp)) le_rfl]
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
  intro v
  change ‖((iteratedFDeriv ℝ n f y v : ℝ) : ℂ)‖ ≤ _
  rw [Complex.norm_real]
  exact ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ n f y) v

/-- Lemma 6.2: uniform scaled jets of all orders `n ≤ m` for the compact real spatial taper
`joinedIncidentSlabTaper`. The constant `A` depends only on `m`, not on `ε`, `K`, `η`, or `center`.
-/
theorem exists_joinedIncidentSlabTaper_jets (m : ℕ) :
    ∃ A ≥ (0 : ℝ), ∀ {ε K η : ℝ},
      ε ∈ Ioc (0 : ℝ) 1 → 1 ≤ K → ε ^ (7 / 8 : ℝ) ≤ η →
      ∀ (center : Space) (n : ℕ), n ≤ m → ∀ y : Space,
        ‖iteratedFDeriv ℝ n (fun x => (joinedIncidentSlabTaper ε K η center x : ℂ)) y‖ ≤
          A * η ^ n := by
  obtain ⟨C₀, hC₀, hst⟩ := exists_bound_iteratedFDeriv_smoothTransition m
  obtain ⟨C₁, hC₁, hbm⟩ := HasCompactSupport.exists_bound_iteratedFDeriv
    hasCompactSupport_joinedIncidentUnitBump contDiff_joinedIncidentUnitBump m
  let C : ℝ := (4 : ℝ) ^ m * max C₀ C₁
  have hC : 0 ≤ C := by positivity
  let A₂ : ℝ := (2 : ℝ) ^ m * (C * C)
  have hA₂ : 0 ≤ A₂ := by positivity
  let A : ℝ := (2 : ℝ) ^ m * (A₂ * A₂)
  refine ⟨A, by positivity, ?_⟩
  intro ε K η hε hK hη center n hn y
  have hεp : 0 < ε ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hε.1 _
  have hεq : 0 < ε ^ (7 / 8 : ℝ) := Real.rpow_pos_of_pos hε.1 _
  have hη₀ : 0 ≤ η := hεq.le.trans hη
  let T₂L := joinedIncidentAffine ((2 * ε ^ (7 / 8 : ℝ)) • joinedIncidentCoordCLM 2) 2
  let T₂R := joinedIncidentAffine ((-(4 * ε / K)) • joinedIncidentCoordCLM 2) (2 - 4 / K)
  let T₀ := joinedIncidentAffine (η • joinedIncidentCoordCLM 0) (-(η * center 0))
  let T₁ := joinedIncidentAffine (η • joinedIncidentCoordCLM 1) (-(η * center 1))
  have hL_eq : joinedIncidentSlabTaper ε K η center =
      fun x => (Real.smoothTransition (T₂L x) * Real.smoothTransition (T₂R x)) *
        (joinedIncidentUnitBump (T₀ x) * joinedIncidentUnitBump (T₁ x)) := by
    funext x
    simp only [joinedIncidentSlabTaper, joinedIncidentRadialEnvelope,
      joinedIncidentLeftTransition, inwardRadialCutoff, T₂L, T₂R, T₀, T₁,
      joinedIncidentAffine_apply, smul_apply, smul_eq_mul, joinedIncidentCoordCLM_apply]
    have hl : (1 + ε * x 2 - (1 - ε ^ (1 / 8 : ℝ))) / (ε ^ (1 / 8 : ℝ) / 2) =
        2 * ε ^ (7 / 8 : ℝ) * x 2 + 2 := by
      have hdiv : ε / ε ^ (1 / 8 : ℝ) = ε ^ (7 / 8 : ℝ) := by
        have := Real.rpow_sub hε.1 (1 : ℝ) (1 / 8 : ℝ)
        rw [Real.rpow_one] at this
        simpa only [show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num] using this.symm
      rw [← hdiv]
      field_simp [hεp.ne']
      ring
    have hr : 2 - 4 * ((1 + ε * x 2) / K) = -(4 * ε / K) * x 2 + (2 - 4 / K) := by
      ring
    have h0 : η * (x 0 - center 0) = η * x 0 + -(η * center 0) := by ring
    have h1 : η * (x 1 - center 1) = η * x 1 + -(η * center 1) := by ring
    rw [hl, hr, h0, h1]
  have h2εq : 0 ≤ 2 * ε ^ (7 / 8 : ℝ) := mul_nonneg (by norm_num) hεq.le
  have h4ε : 0 ≤ 4 * ε := mul_nonneg (by norm_num) hε.1.le
  have h4εK : 0 ≤ 4 * ε / K := div_nonneg h4ε (zero_le_one.trans hK)
  have hT₂L : ‖T₂L.contLinear‖ ≤ 4 * η := by
    rw [joinedIncidentAffine_contLinear, norm_smul, Real.norm_of_nonneg h2εq]
    calc
      2 * ε ^ (7 / 8 : ℝ) * ‖joinedIncidentCoordCLM 2‖ ≤ 2 * ε ^ (7 / 8 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (norm_joinedIncidentCoordCLM_le 2) h2εq
      _ ≤ 4 * η := by linarith only [hη, hεq]
  have hT₂R : ‖T₂R.contLinear‖ ≤ 4 * η := by
    rw [joinedIncidentAffine_contLinear, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg h4εK]
    have hεle : ε ≤ ε ^ (7 / 8 : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2 (by norm_num : (7 / 8 : ℝ) ≤ 1)
    have hdiv : 4 * ε / K ≤ 4 * ε := div_le_self h4ε hK
    calc
      4 * ε / K * ‖joinedIncidentCoordCLM 2‖ ≤ 4 * ε / K * 1 :=
        mul_le_mul_of_nonneg_left (norm_joinedIncidentCoordCLM_le 2) h4εK
      _ ≤ 4 * η := by linarith only [hdiv, hεle, hη]
  have hT₀ : ‖T₀.contLinear‖ ≤ 4 * η := by
    rw [joinedIncidentAffine_contLinear, norm_smul, Real.norm_of_nonneg hη₀]
    calc
      η * ‖joinedIncidentCoordCLM 0‖ ≤ η * 1 :=
        mul_le_mul_of_nonneg_left (norm_joinedIncidentCoordCLM_le 0) hη₀
      _ ≤ 4 * η := by linarith only [hη₀]
  have hT₁ : ‖T₁.contLinear‖ ≤ 4 * η := by
    rw [joinedIncidentAffine_contLinear, norm_smul, Real.norm_of_nonneg hη₀]
    calc
      η * ‖joinedIncidentCoordCLM 1‖ ≤ η * 1 :=
        mul_le_mul_of_nonneg_left (norm_joinedIncidentCoordCLM_le 1) hη₀
      _ ≤ 4 * η := by linarith only [hη₀]
  have hpow (j : ℕ) (hj : j ≤ m) :
      max C₀ C₁ * (4 * η) ^ j ≤ C * η ^ j := by
    rw [mul_pow]
    calc
      max C₀ C₁ * ((4 : ℝ) ^ j * η ^ j)
          = (4 : ℝ) ^ j * max C₀ C₁ * η ^ j := by ring
      _ ≤ (4 : ℝ) ^ m * max C₀ C₁ * η ^ j :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj)
            (hC₀.trans (le_max_left _ _)))
          (pow_nonneg hη₀ j)
  have hf_st (T : Space →ᴬ[ℝ] ℝ) (hT : ‖T.contLinear‖ ≤ 4 * η) (j : ℕ) (hj : j ≤ m) (x : Space) :
      ‖iteratedFDeriv ℝ j (Real.smoothTransition ∘ T) x‖ ≤ C * η ^ j :=
    (norm_iteratedFDeriv_comp_affine_le Real.smoothTransition.contDiff T
      (hC₀.trans (le_max_left _ _)) hT j
      (fun t => (hst j hj t).trans (le_max_left _ _)) x).trans (hpow j hj)
  have hf_bm (T : Space →ᴬ[ℝ] ℝ) (hT : ‖T.contLinear‖ ≤ 4 * η) (j : ℕ) (hj : j ≤ m) (x : Space) :
      ‖iteratedFDeriv ℝ j (joinedIncidentUnitBump ∘ T) x‖ ≤ C * η ^ j :=
    (norm_iteratedFDeriv_comp_affine_le contDiff_joinedIncidentUnitBump T
      (hC₀.trans (le_max_left _ _)) hT j
      (fun t => (hbm j hj t).trans (le_max_right _ _)) x).trans (hpow j hj)
  have hsT (T : Space →ᴬ[ℝ] ℝ) : ContDiff ℝ ∞ T := by
    rw [T.decomp]
    exact T.contLinear.contDiff.add contDiff_const
  have hrad : ∀ j ≤ m, ∀ x,
      ‖iteratedFDeriv ℝ j (fun z => Real.smoothTransition (T₂L z) * Real.smoothTransition (T₂R z)) x‖ ≤
        A₂ * η ^ j := fun j hj x =>
    norm_iteratedFDeriv_mul_scaled (Real.smoothTransition.contDiff.comp (hsT T₂L))
      (Real.smoothTransition.contDiff.comp (hsT T₂R)) hC hC hη₀ hj
      (hf_st T₂L hT₂L) (hf_st T₂R hT₂R) x
  have htr : ∀ j ≤ m, ∀ x,
      ‖iteratedFDeriv ℝ j (fun z => joinedIncidentUnitBump (T₀ z) * joinedIncidentUnitBump (T₁ z)) x‖ ≤
        A₂ * η ^ j := fun j hj x =>
    norm_iteratedFDeriv_mul_scaled (contDiff_joinedIncidentUnitBump.comp (hsT T₀))
      (contDiff_joinedIncidentUnitBump.comp (hsT T₁)) hC hC hη₀ hj
      (hf_bm T₀ hT₀) (hf_bm T₁ hT₁) x
  refine (norm_iteratedFDeriv_ofReal_le (contDiff_joinedIncidentSlabTaper ε K η center) n y).trans ?_
  rw [hL_eq]
  exact norm_iteratedFDeriv_mul_scaled
    ((Real.smoothTransition.contDiff.comp (hsT T₂L)).mul
      (Real.smoothTransition.contDiff.comp (hsT T₂R)))
    ((contDiff_joinedIncidentUnitBump.comp (hsT T₀)).mul
      (contDiff_joinedIncidentUnitBump.comp (hsT T₁)))
    hA₂ hA₂ hη₀ hn hrad htr y

end Jets

section Consumers

/-- Section 5.3: direct instantiation of `exists_joinedIncidentMiddleHarmonic_bounds`
(`NLW/Radial/JoinedMiddleHarmonics.lean`) with the affine chart map and the compact real spatial
taper for Lemma 6.2. -/
theorem exists_joinedIncidentSlab_middleHarmonic_bounds {N : ℕ} {Λ : ℝ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) :
    ∃ δ > (0 : ℝ), ∀ (lam : ℝ × ℝ → ℝ), ContDiff ℝ ∞ lam → HasCompactSupport lam →
      (∀ y, lam y ∈ Icc (0 : ℝ) 1) → ∀ (i : AngularIndex N)
        {ε K η ρ : ℝ}, 0 < ε → ε ^ (1 / 8 : ℝ) < δ → 0 < K → 0 < η →
        ∀ (center : Space) (u₀ : ℝ × ℝ) (J : Space → ℝ) (σ : ℝ),
        let z := joinedIncidentChartMap ε ρ center u₀
        let χ := joinedIncidentSlabTaper ε K η center
        (∀ ξ, J ξ ∈ Icc (0 : ℝ) 1) → (Complex.ofReal ∘ J).HasTemperateGrowth →
        let L := waveCancellationQuotient (angularRadial N Λ i)
          (angularWaveVector N Λ i).1 (angularWaveVector N Λ i).2 J
        L.HasTemperateGrowth → ∀ (d : ℝ), 0 ≤ d →
        (∀ ξ, ‖L ξ‖ ≤ d * sobolevWeight (-2) ξ) →
        let M := joinedIncidentMiddleHarmonic N Λ lam i z χ J σ
        ∃ b : ℤ → ℝ, (∀ l, 0 ≤ b l) ∧ Summable b ∧
          (Summable fun l : ℤ => |(l : ℝ)| * b l) ∧
          (∀ l v, schwartzWaveSeminorm 1 (M l v) ≤ b l * schwartzWaveSeminorm (-1) v) ∧
          ∀ l u v, ⟪shellWaveEmbedding (M l u), shellWaveEmbedding v⟫_ℂ =
            ⟪shellWaveEmbedding u, shellWaveEmbedding (M (-l) v)⟫_ℂ := by
  obtain ⟨δ, hδ, hmid⟩ := exists_joinedIncidentMiddleHarmonic_bounds hN hΛ
  refine ⟨δ, hδ, ?_⟩
  intro lam hlam hcomp hrange i ε K η ρ hε hεδ hK hη center u₀ J σ z χ
  exact hmid lam hlam hcomp hrange i z χ J σ
    (contDiff_joinedIncidentChartMap ε ρ center u₀)
    (contDiff_joinedIncidentSlabTaper ε K η center)
    (hasCompactSupport_joinedIncidentSlabTaper hε hK hη center)
    (fun y hy => (tsupport_joinedIncidentSlabTaper_mem_interior hε hK hεδ center u₀ y hy).2)

/-- (5.6): direct instantiation of `exists_joinedConeAmplitude_jets`
(`NLW/Radial/JoinedConeRemainder.lean`) with the affine chart map and the compact real spatial taper
for Lemma 6.2 at scale `η = ε ^ (7 / 8 : ℝ)`. -/
theorem exists_joinedIncidentSlab_coneAmplitude_jets {N : ℕ} {Λ : ℝ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) (m k : ℕ) :
    ∃ δ > (0 : ℝ), ∃ A ≥ (0 : ℝ), ∀ lam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ lam →
      HasCompactSupport lam → (∀ y, lam y ∈ Icc (0 : ℝ) 1) →
      ∃ B : AngularIndex N → ℝ, (∀ i, 0 ≤ B i) ∧
      ∀ {ε K ρ : ℝ}, ε ∈ Ioc (0 : ℝ) 1 → ε ^ (1 / 8 : ℝ) < δ → 1 ≤ K →
        ρ ∈ Icc (0 : ℝ) (ε ^ (7 / 8 : ℝ)) →
        ∀ (center : Space) (u₀ : ℝ × ℝ) (θ : OuterTorus),
        let η := ε ^ (7 / 8 : ℝ)
        let L := joinedIncidentChartMap ε ρ center u₀
        let χ := joinedIncidentSlabTaper ε K η center
        let a := joinedConeAmplitude N Λ lam L χ θ
        (∀ i l, ContDiff ℝ ∞ (a i l)) ∧ (∀ i l, HasCompactSupport (a i l)) ∧
        (∀ i l n, n ≤ m → ∀ y, ‖iteratedFDeriv ℝ n (a i l) y‖ ≤
          (B i * A) * η ^ n / (1 + |(l.1 : ℝ)|) ^ k) ∧
        ∀ i y, ‖∑' l : {l : ℤ // l ≠ 0},
          (waveShiftRadialFactor l.1 (angularRadial N Λ i) * a i l y) *
          l2ModulationPhase (waveShiftFrequency l.1 (angularRadial N Λ i)
            (angularWaveVector N Λ i).1 (angularWaveVector N Λ i).2) y‖ ≤
          joinedConePrincipalConstant / N := by
  obtain ⟨δ, hδ, hcone⟩ := exists_joinedConeAmplitude_jets hN hΛ m k
  obtain ⟨A, hA, hjets⟩ := exists_joinedIncidentSlabTaper_jets m
  refine ⟨δ, hδ, A, hA, ?_⟩
  intro lam hlam hcomp hrange
  obtain ⟨B, hB, h⟩ := hcone lam hlam hcomp hrange
  refine ⟨B, hB, ?_⟩
  intro ε K ρ hε hεδ hK hρ center u₀ θ η L χ a
  have hK₀ : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hη : 0 ≤ η := Real.rpow_nonneg hε.1.le _
  have hηpos : 0 < η := Real.rpow_pos_of_pos hε.1 _
  exact h L χ θ
    (contDiff_joinedIncidentSlabTaper ε K η center)
    (hasCompactSupport_joinedIncidentSlabTaper hε.1 hK₀ hηpos center)
    (abs_joinedIncidentSlabTaper_le_one ε K η center)
    (fun y hy => (tsupport_joinedIncidentSlabTaper_mem_interior hε.1 hK₀ hεδ center u₀ y hy).1)
    hη
    (norm_joinedIncidentChartMap_contLinear_le_rpow hε hρ center u₀)
    hA
    (fun n hn y => hjets hε hK le_rfl center n hn y)

end Consumers

end NLW

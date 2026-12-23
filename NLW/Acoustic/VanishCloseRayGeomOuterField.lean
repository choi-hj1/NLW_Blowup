module

public import NLW.Acoustic.VanishCloseRayGeomCap
public import NLW.Acoustic.VanishCloseRayGeomUnit

import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outer clause of the weighted geometry

Section 7.7. At a low state with `κ ≤ K` the estimates (7.30), (7.33) and (2.11) are combined: the
rate of `κ`, the expansion rate in terms of `1 + κ R_κ / R` and `R_a / R`, and the derivative of
`Z_*`. The control is compared with the copy speed `s √(1 + 2 α)`.

* `RayGeomPrimitiveData`: the function `Z_*` on the base with the time angles of the phase.
* `RayGeomPhaseData.outer_field`: the estimates at a low state.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "RayT" => TorusRayPhase Space
local notation "RayR" => ResolvedRayPhase Space
local notation "Base" => TorusPhase × Space
local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space
local notation "Seed" => Angles × ℝ × Space

/-- The function `Zt` on the base is `Z_*` in the time angles in which the phase `f` has the outer
profile `Gc`. It is `C¹` over the torus and the closed ball of radius `R`. -/
structure RayGeomPrimitiveData (Ω rate : Angles) (f Zt : Base → ℝ) (R α L K : ℝ)
    (Gc Zs : Seed → ℝ) : Prop where
  regular : ∀ p ∈ torusPhaseSet, ∀ y ∈ closedBall (0 : Space) R, ContDiffAt ℝ 1 Zt (p, y)
  angle : ∀ p ∈ torusPhaseSet, ∃ θ : Angles,
    (∀ y : Space, interiorSimilarityRadius α L K ≤ ‖y‖ →
      (fun z ↦ f (rayGeomOrbit Ω p z)) =ᶠ[𝓝 ((0 : ℝ), y)]
        outerSimilarityGraph α L (rayGeomSlice rate θ Gc)) ∧
    ∀ z : ST, Zt (rayGeomOrbit Ω p z) = rayGeomCut α L K Zs (z.1 • rate + θ, z.2)

/-- The error `o(1)` in the derivative of `Z_*`. -/
@[expose] def rayGeomPrimitiveLoss (α ε C K C₁ V : ℝ) : ℝ :=
  C₁ * (raySmallMotionError α (5 * C * K) (rayOuterConst C K) C (C * ε) +
    2 * (5 * C * K) * (1 + V) * (C * ε))

/-- The common coefficient of `X + |P₀| + √X`. -/
@[expose] def rayGeomWeightConst (C K C₁ : ℝ) : ℝ := (1 + C₁) * rayGeomRateConst C K

/-- The common Lipschitz constant in the control. -/
@[expose] def rayGeomControlConst (α C K C₁ : ℝ) : ℝ :=
  (1 + C₁) * raySmallMotionLip α (5 * C * K) (rayOuterConst C K)

variable {R₀ : ℝ} {ι : Type*} {S : GraphJoinPlateauLimitSymbols R₀} {f Zt : Base → ℝ}
  {q α L K ε Λ d C c C₁ η L₁ L₂ : ℝ} {rate : Angles}
  {center : ι → Metric.sphere (0 : Space) (nullSphereRadius (α * L))} {Gc Zs : Seed → ℝ}

/-- The outer cosine at a low state is at most one. -/
theorem abs_outer_cosine_le (hd : RayGeomPhaseData S f q α L K ε Λ d C c rate center Gc) {N : ℝ}
    {x : RayR} (hx : x ∈ vanishCloseLowStates S N) :
    |S.pathCosine (pathOuterCoordinate f) (resolvedRayUnit x)| ≤ 1 :=
  S.abs_pathCosine_le_one (q := resolvedRayUnit x) hx.1.1 hx.2.1
    (hd.symbols.metric_symm (p := x.1) (y := x.2.1) hx.1.1
      (closedBall_subset_closedBall hd.radius_lt.le hx.2.1)) _

/-- **The outer clause at a low state** ((7.30), (7.33), (2.11)) for `s = ± 1` and an arbitrary
control `v` with `|v| ≤ V`. The numbers `phase`, `phaseA`, `radial` are `1 + κ R_κ / R`, `∂_a Z_*`
and `R_a / R` at the state, where `a` is the slow time. -/
theorem RayGeomPhaseData.outer_field
    (hd : RayGeomPhaseData S f q α L K ε Λ d C c rate center Gc)
    (h : RayGeomRange α L K ε Λ C c K) (hBα : 16 * (α * rayOuterConst C K ^ 3) ≤ 1)
    (hCε : C * ε ≤ 1)
    (hZ : RayPhasePrimitive (nullSphereRadius (α * L)) K ε η C C₁ L₁ L₂ rate Gc Zs)
    (hZt : RayGeomPrimitiveData S.Ω rate f Zt R₀ α L K Gc Zs)
    (hcone : ∀ y ∈ closedBall (0 : Space) R₀, -(1 / 4 : ℝ) < rayGeomKappa α L y)
    {N : ℝ} {x : RayR} (hx : x ∈ vanishCloseLowStates S N) (hκ : rayGeomKappa α L x.2.1 ≤ K) :
    let κ := rayGeomKappa α L x.2.1
    let R := rayGeomRadialRead α L f (x.1, x.2.1)
    let no := S.pathCosine (pathOuterCoordinate f) (resolvedRayUnit x)
    1 / (5 * C * K) ≤ R ∧ κ - 1 / R ≤ C₁ * ε ∧ |no| ≤ 1 ∧
    ∃ phase phaseA radial : ℝ, phaseA - η ≤ phase ∧ |radial| ≤ C / Λ ^ 2 ∧
      ∀ s : ℝ, s ^ 2 = 1 → ∀ δ v V : ℝ, |v| ≤ V →
        let X := (1 - s * no) / α / R
        let u := (torusRayVelocity S.k S.mom S.Ω δ (resolvedRayUnit x) v).2.1
        let loss := rayGeomControlConst α C K C₁ * |v - s * √(1 + 2 * α)|
        0 ≤ (1 - s * no) / α ∧
        X / 4 - (κ - 1 / R) - (raySmallMotionError α (5 * C * K) (rayOuterConst C K) C (C * ε) +
          loss) ≤ s * rayGeomKappaRate α L x.2.1 u ∧
        |resolvedRayError S.k S.mom S.Ω x - (phase + radial)| ≤
          rayGeomWeightConst C K C₁ * (X + √X) + rayGeomRateLoss α ε C K + loss ∧
        |v * phaseA + fderiv ℝ Zt (x.1, x.2.1) (-v • torusAngularVelocity S.Ω x.1, u)| ≤
          rayGeomWeightConst C K C₁ * (X + |κ - 1 / R| + √X) + rayGeomPrimitiveLoss α ε C K C₁ V +
            loss := by
  intro κ R no
  have hα := h.α_pos
  have hC := h.one_le_C
  have hC₀ : 0 < C := one_pos.trans_le hC
  have hJ := h.radius_pos
  have hp := hx.1.1
  have hu : ‖x.2.2.2‖ = 1 := hx.1.2.2
  have hk : 0 < S.k (resolvedRayUnit x) := S.magnitude_lowStates_pos hx
  have hx₀ : x.2.1 ≠ 0 := h.ne_zero hκ
  obtain ⟨θ, hθ, horb⟩ := hZt.angle x.1 hp
  have hgerm := hθ x.2.1 ((interiorSimilarityRadius_le_iff hα h.L_pos h.K_nonneg x.2.1).2 hκ)
  have hκ' : κ ∈ Icc (-(1 / 4 : ℝ)) K := ⟨(hcone _ hx.2.1).le, hκ⟩
  have hP₁ : 1 ≤ 5 * C * K := by
    have := mul_le_mul hC h.two_le zero_le_two (zero_le_one.trans hC)
    linarith only [this]
  have hc : RayGeomChartAt S.Ω f α L (5 * C * K) (rayGeomSlice rate θ Gc) x.1 x.2.1 :=
    { smooth := hd.symbols.smooth
      α_pos := hα
      L_pos := h.L_pos
      L_le := h.L_le
      α_lt := h.α_lt
      one_le_radius := h.radius
      one_le := hP₁
      small := h.small
      ne_zero := hx₀
      germ := hgerm
      bounds := hd.bounds.profileBounds hC h.one_le_Λ h.ε_pos.le h.ε_le h.two_le le_rfl θ hκ' _ }
  have hR : R = phaseGraphRadial (rayGeomSlice rate θ Gc)
      (0, κ, (sphereNormalize x.2.1 : Space)) := hc.radialRead_eq
  have hR' : phaseGraphRadial (rayGeomSlice rate θ Gc) (0, rayGeomKappa α L (resolvedRayUnit x).2.1,
      (sphereNormalize (resolvedRayUnit x).2.1 : Space)) = R := hc.radialRead_eq.symm
  have hstate (s : ℝ) (hs : s ^ 2 = 1) (δ v V : ℝ) (hv : |v| ≤ V) :=
    hd.outer_state h hBα hCε (x := resolvedRayUnit x) hp hx.2.1 hκ hk hgerm hs (δ := δ) hv
  have hdef := hZ.defect θ κ hκ' (sphereNormalize x.2.1)
  obtain ⟨Za, hZa, hdisp⟩ := rayGeomPrimitive_displacement hZ hα h.L_pos h.K_nonneg h.core hJ.ne'
    horb ((hZt.regular x.1 hp x.2.1 hx.2.1).differentiableAt (by simp)) (hcone _ hx.2.1) hκ
  have hC₁ : 0 ≤ C₁ := (add_nonneg (abs_nonneg _) (norm_nonneg _)).trans
    (hZ.gradient θ κ hκ' (sphereNormalize x.2.1))
  rw [← hR] at hdef hZa
  have hno : |no| ≤ 1 := abs_outer_cosine_le hd hx
  have h₁ := hstate 1 (one_pow 2) 0 0 0 (by rw [abs_zero])
  dsimp only at h₁
  rw [hR'] at h₁
  refine ⟨h₁.2.1, (le_max_left _ _).trans hdef, hno, _, Za, _, hZa, h₁.2.2.2.2.2.2.1,
    fun s hs δ v V hv ↦ ?_⟩
  obtain ⟨g₁, g₂, -, g₃, g₄, g₅, -, g₆⟩ := hstate s hs δ v V hv
  rw [hR'] at g₂ g₃ g₄ g₅ g₆
  intro X u loss
  have hR₀ : 0 < R := (div_pos one_pos (one_pos.trans_le hP₁)).trans_le g₂
  have hX : 0 ≤ X := div_nonneg g₁ hR₀.le
  set lip := raySmallMotionLip α (5 * C * K) (rayOuterConst C K) with hlip
  set D := |v - s * √(1 + 2 * α)|
  set e₀ := raySmallMotionError α (5 * C * K) (rayOuterConst C K) C (C * ε)
  set B := rayOuterConst C K
  have hB₁ : 1 ≤ B := one_le_rayOuterConst hC h.two_le
  have hlip₀ : 0 ≤ lip := by
    rw [hlip, raySmallMotionLip]
    positivity
  have hD : 0 ≤ D := abs_nonneg _
  have hloss : lip * D ≤ loss := by
    change lip * D ≤ (1 + C₁) * lip * D
    have : 0 ≤ C₁ * (lip * D) := by positivity
    linarith only [this]
  have hrc : 1 ≤ rayGeomRateConst C K := by
    have h₂ : 1 ≤ C ^ 2 := one_le_pow₀ hC
    have h₃ : 1 ≤ C ^ 2 * B := one_le_mul_of_one_le_of_one_le h₂ hB₁
    change 1 ≤ 100 * C ^ 2 * B
    linarith only [h₃]
  have hsq : 0 ≤ √X := Real.sqrt_nonneg X
  refine ⟨g₁, ?_, ?_, ?_⟩
  · change X / 4 - (κ - 1 / R) - (e₀ + lip * D) ≤ s * rayGeomKappaRate α L x.2.1 u at g₃
    linarith only [g₃, hloss]
  · have h₂ : rayGeomRateConst C K * (X + √X) ≤ rayGeomWeightConst C K C₁ * (X + √X) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [rayGeomWeightConst]
      exact le_mul_of_one_le_left (by linarith only [hrc]) (by linarith only [hC₁])
    have h₃ : 0 ≤ lip * D := by positivity
    refine g₆.trans ?_
    change _ ≤ _ + _ + loss
    linarith only [h₂, h₃, hloss]
  · have h₂ := hdisp (-v) u
    have e₁ : fderiv ℝ Zt (x.1, x.2.1) (-v • torusAngularVelocity S.Ω x.1, u) - -v * Za =
        v * Za + fderiv ℝ Zt (x.1, x.2.1) (-v • torusAngularVelocity S.Ω x.1, u) := by ring
    rw [e₁] at h₂
    refine h₂.trans ?_
    change |rayGeomKappaRate α L x.2.1 u| ≤ 9 / 4 * X + |κ - 1 / R| + e₀ + lip * D at g₄
    change ‖rayGeomAngleRate _ x.2.1 u‖ ≤ 5 * C ^ 2 * B * √X + 2 * (5 * C * K) * (1 + V) * (C * ε)
      at g₅
    have h₃ := mul_le_mul_of_nonneg_left (add_le_add g₄ g₅) hC₁
    refine h₃.trans ?_
    have hCB : 0 ≤ C ^ 2 * B := by positivity
    have hCB₁ : 1 ≤ C ^ 2 * B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) hB₁
    have h₄ : 9 / 4 * X + |κ - 1 / R| + 5 * C ^ 2 * B * √X ≤
        100 * C ^ 2 * B * (X + |κ - 1 / R| + √X) := by
      have k₁ := mul_le_mul_of_nonneg_right hCB₁ hX
      have k₂ := mul_le_mul_of_nonneg_right hCB₁ (abs_nonneg (κ - 1 / R))
      have k₃ := mul_nonneg hCB hsq
      linarith only [k₁, k₂, k₃, hX, abs_nonneg (κ - 1 / R)]
    have h₅ := mul_le_mul_of_nonneg_left h₄ hC₁
    have h₆ : C₁ * (100 * C ^ 2 * B * (X + |κ - 1 / R| + √X)) ≤
        rayGeomWeightConst C K C₁ * (X + |κ - 1 / R| + √X) := by
      have h₇ : 0 ≤ 100 * C ^ 2 * B * (X + |κ - 1 / R| + √X) := by positivity
      change _ ≤ (1 + C₁) * (100 * C ^ 2 * B) * _
      linarith only [h₇]
    have h₈ : C₁ * (lip * D) ≤ loss := by
      change _ ≤ (1 + C₁) * lip * D
      have : 0 ≤ lip * D := by positivity
      linarith only [this]
    rw [rayGeomPrimitiveLoss]
    change _ ≤ _ + C₁ * (e₀ + _) + loss
    linarith only [h₅, h₆, h₈]

end NLW

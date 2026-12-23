module

public import NLW.Radial.WaveActualCoefficientSphere
public import NLW.Radial.WaveActualCoefficientWords

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The large coefficient as a smooth function of the outer variables

Lemma 6.2: `P₁ = χ(κ) (1/R_b - 1/R^app)` with `κ = 1 + ε x`. Only the values on the unit sphere are
used. This file writes them as a function of `(x, R y, θ)` and, under smoothness and periodicity
hypotheses on the correction `U`, extends them to a smooth function.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Cover" => (ℝ × ℝ) × ℝ × Space
local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer

/-- The large coefficient `χ (1/R_b - 1/R^app)` at `(x, Θ, y)` with `κ = 1 + ε x`. Here `R^app = R_b
+ 2 ∂_κ (χ_K U)` is the velocity of the interior approximation, whose correction of the radial
background is `χ_K U`. The angles of `U` have period `2 π`, and those of `Θ` have period one. -/
@[expose] noncomputable def waveActualOuter (ε α L : ℝ) (v : ℝ → ℝ) (K : ℝ) (U : Cover → ℝ)
    (z : Outer) : ℝ :=
  waveActualLeft ε (1 + ε * z.1) * (1 / radialRatio α L v (radialXi α L (1 + ε * z.1)) -
    1 / (radialRatio α L v (radialXi α L (1 + ε * z.1)) + 2 * deriv (fun κ =>
      inwardRadialCutoff (κ / K) * U ((2 * Real.pi) • z.2.1, κ, z.2.2)) (1 + ε * z.1)))

variable {ε α L K R : ℝ} {v : ℝ → ℝ} {U : Cover → ℝ}

private theorem continuous_kappa (ε : ℝ) : Continuous (waveActualKappa ε) :=
  continuous_const.add (continuous_const.mul continuous_fst)

private theorem scaled_eq_zero_left (hε : 0 < ε) {w : InwardSpherePoint}
    (hw : waveActualKappa ε w < 1 - 3 / 4 * ε ^ (1 / 8 : ℝ)) :
    waveActualScaled ε α L v R K U =ᶠ[𝓝 w] fun _ => 0 := by
  filter_upwards [(continuous_kappa ε).continuousAt.eventually (Iio_mem_nhds hw)] with u hu
  have hu : waveActualKappa ε u < 1 - 3 / 4 * ε ^ (1 / 8 : ℝ) := hu
  rw [waveActualScaled, waveActualLarge, waveActualLeft_eq_zero hε hu.le, zero_mul]

private theorem velocity_eq_zero_right (hK : 0 < K) {w : InwardSpherePoint}
    (hw : K / 2 < waveActualKappa ε w) : waveActualVelocity ε R K U =ᶠ[𝓝 w] fun _ => 0 := by
  have h₁ : (fun w => inwardRadialCutoff (waveActualKappa ε w / K) * U (waveActualCover ε R w))
      =ᶠ[𝓝 w] fun _ => 0 := by
    filter_upwards [(continuous_kappa ε).continuousAt.eventually (Ioi_mem_nhds hw)] with u hu
    have hu : K / 2 < waveActualKappa ε u := hu
    rw [inwardRadialCutoff_eq_zero ((le_div_iff₀ hK).2 (by linarith only [hu])), zero_mul]
  filter_upwards [waveActualRadial_congr h₁] with u hu
  rw [waveActualVelocity, hu, waveActualRadial_eq_zero (differentiableAt_const _) fun _ => rfl,
    mul_zero]

private theorem scaled_eq_zero_right (hK : 0 < K) {w : InwardSpherePoint}
    (hw : K / 2 < waveActualKappa ε w) :
    waveActualScaled ε α L v R K U =ᶠ[𝓝 w] fun _ => 0 := by
  filter_upwards [velocity_eq_zero_right (R := R) (U := U) hK hw] with u hu
  rw [waveActualScaled, waveActualLarge, hu, add_zero, sub_self, mul_zero]

/-- The large coefficient in the variables `(x, R y, θ)` is smooth at the points of the sphere, if
it is so for `1 - ε^(1/8) < κ ≤ K`. -/
theorem contDiffAt_waveActualScaled (hε : 0 < ε) (hK : 0 < K)
    (h : ∀ w : InwardSpherePoint, ‖w.2.1‖ = R → 1 - ε ^ (1 / 8 : ℝ) < waveActualKappa ε w →
      waveActualKappa ε w ≤ K → ContDiffAt ℝ ∞ (waveActualScaled ε α L v R K U) w)
    {w : InwardSpherePoint} (hw : ‖w.2.1‖ = R) :
    ContDiffAt ℝ ∞ (waveActualScaled ε α L v R K U) w := by
  have hη : 0 < ε ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hε _
  by_cases h₁ : waveActualKappa ε w < 1 - 3 / 4 * ε ^ (1 / 8 : ℝ)
  · exact contDiffAt_const.congr_of_eventuallyEq (scaled_eq_zero_left hε h₁)
  · by_cases h₂ : K / 2 < waveActualKappa ε w
    · exact contDiffAt_const.congr_of_eventuallyEq (scaled_eq_zero_right hK h₂)
    · exact h w hw (by linarith only [not_lt.1 h₁, hη]) (by linarith only [not_lt.1 h₂, hK])

/-- The bounds of the derivatives at the points of the sphere, if they hold for
`1 - ε^(1/8) < κ ≤ K`. -/
theorem waveActualJet_waveActualScaled {n : ℕ} {B : ℝ} (hε : 0 < ε) (hK : 0 < K) (hB : 0 ≤ B)
    (h : ∀ w : InwardSpherePoint, ‖w.2.1‖ = R → 1 - ε ^ (1 / 8 : ℝ) < waveActualKappa ε w →
      waveActualKappa ε w ≤ K → WaveActualJet n (waveActualScaled ε α L v R K U) w B)
    {w : InwardSpherePoint} (hw : ‖w.2.1‖ = R) :
    WaveActualJet n (waveActualScaled ε α L v R K U) w B := by
  have hη : 0 < ε ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hε _
  have h₀ : WaveActualJet n (fun _ : InwardSpherePoint => (0 : ℝ)) w B :=
    (WaveActualJet.const n (0 : ℝ) w).mono (by rwa [abs_zero])
  by_cases h₁ : waveActualKappa ε w < 1 - 3 / 4 * ε ^ (1 / 8 : ℝ)
  · exact h₀.congr (scaled_eq_zero_left hε h₁)
  · by_cases h₂ : K / 2 < waveActualKappa ε w
    · exact h₀.congr (scaled_eq_zero_right hK h₂)
    · exact h w hw (by linarith only [not_lt.1 h₁, hη]) (by linarith only [not_lt.1 h₂, hK])

/-- The derivative in `x` of the large coefficient vanishes for `κ ≤ 1 - ε^(1/8)` and for
`κ > K`. -/
theorem waveActualRadial_waveActualScaled_eq_zero (hε : 0 < ε) (hK : 0 < K) {w : InwardSpherePoint}
    (hw : waveActualKappa ε w ≤ 1 - ε ^ (1 / 8 : ℝ) ∨ K < waveActualKappa ε w) :
    waveActualRadial (waveActualScaled ε α L v R K U) w = 0 := by
  have hη : 0 < ε ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hε _
  have h₁ : waveActualScaled ε α L v R K U =ᶠ[𝓝 w] fun _ => 0 := by
    rcases hw with hw | hw
    · exact scaled_eq_zero_left hε (by linarith only [hw, hη])
    · exact scaled_eq_zero_right hK (by linarith only [hw, hK])
  rw [(waveActualRadial_congr h₁).self_of_nhds]
  exact waveActualRadial_eq_zero (differentiableAt_const _) fun _ => rfl

/-- On the unit sphere the large coefficient is the function `waveActualScaled` of `(x, R y, 2 π
Θ)`, if `U` is differentiable at the points of the sphere with `1 - ε^(1/8) < κ ≤ K`. -/
theorem waveActualOuter_eq_scaled (hε : 0 < ε) (hK : 0 < K) (hR : 0 < R)
    (hU : ∀ w : InwardSpherePoint, ‖w.2.1‖ = R → 1 - ε ^ (1 / 8 : ℝ) < waveActualKappa ε w →
      waveActualKappa ε w ≤ K → DifferentiableAt ℝ (fun w => U (waveActualCover ε R w)) w)
    {z : Outer} (hz : ‖z.2.2‖ = 1) :
    waveActualOuter ε α L v K U z = waveActualScaled ε α L v R K U (waveActualScale R z) := by
  have hη : 0 < ε ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hε _
  set w := waveActualScale R z with hw
  have hκ : waveActualKappa ε w = 1 + ε * z.1 := rfl
  have hwR : ‖w.2.1‖ = R := by
    change ‖R • z.2.2‖ = R
    rw [norm_smul, hz, mul_one, Real.norm_of_nonneg hR.le]
  by_cases h₁ : 1 + ε * z.1 < 1 - 3 / 4 * ε ^ (1 / 8 : ℝ)
  · rw [(scaled_eq_zero_left hε (hκ.trans_lt h₁)).self_of_nhds, waveActualOuter,
      waveActualLeft_eq_zero hε h₁.le, zero_mul]
  · by_cases h₂ : K / 2 < 1 + ε * z.1
    · have h₃ : (fun κ => inwardRadialCutoff (κ / K) * U ((2 * Real.pi) • z.2.1, κ, z.2.2))
          =ᶠ[𝓝 (1 + ε * z.1)] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds h₂] with κ hκ
        have hκ : K / 2 < κ := hκ
        rw [inwardRadialCutoff_eq_zero ((le_div_iff₀ hK).2 (by linarith only [hκ])), zero_mul]
      rw [(scaled_eq_zero_right hK (h₂.trans_eq hκ.symm)).self_of_nhds, waveActualOuter,
        h₃.deriv_eq, deriv_const, mul_zero, add_zero, sub_self, mul_zero]
    · have hd := hU w hwR (by rw [hκ]; linarith only [not_lt.1 h₁, hη])
        (by rw [hκ]; linarith only [not_lt.1 h₂, hK])
      let f : InwardSpherePoint → ℝ := fun w =>
        inwardRadialCutoff (waveActualKappa ε w / K) * U (waveActualCover ε R w)
      have hf : DifferentiableAt ℝ f w := by
        have h₃ : Differentiable ℝ fun w : InwardSpherePoint => (1 + ε * w.1) / K := by fun_prop
        exact ((contDiff_inwardRadialCutoff.differentiable (by simp) _).comp w (h₃ w)).mul hd
      have hline : HasDerivAt (fun κ : ℝ => (((κ - 1) / ε, w.2) : InwardSpherePoint))
          (ε⁻¹ • ((1, 0, 0) : InwardSpherePoint)) (1 + ε * z.1) := by
        have h₃ := (((hasDerivAt_id' (1 + ε * z.1)).sub_const 1).div_const ε).prodMk
          (hasDerivAt_const (1 + ε * z.1) w.2)
        refine h₃.congr_deriv ?_
        refine Prod.ext ?_ (smul_zero ε⁻¹).symm
        change 1 / ε = ε⁻¹ * 1
        rw [one_div, mul_one]
      have hpt (κ : ℝ) : f ((κ - 1) / ε, w.2) =
          inwardRadialCutoff (κ / K) * U ((2 * Real.pi) • z.2.1, κ, z.2.2) := by
        have h₃ : waveActualKappa ε (((κ - 1) / ε, w.2) : InwardSpherePoint) = κ := by
          change 1 + ε * ((κ - 1) / ε) = κ
          rw [mul_div_cancel₀ _ hε.ne', add_sub_cancel]
        have h₄ : waveActualCover ε R (((κ - 1) / ε, w.2) : InwardSpherePoint) =
            ((2 * Real.pi) • z.2.1, κ, z.2.2) := by
          rw [waveActualCover, h₃]
          change ((2 * Real.pi) • z.2.1, κ, R⁻¹ • R • z.2.2) = _
          rw [inv_smul_smul₀ hR.ne']
        change inwardRadialCutoff (waveActualKappa ε _ / K) * U (waveActualCover ε R _) = _
        rw [h₃, h₄]
      have h₅ : (((1 + ε * z.1 - 1) / ε, w.2) : InwardSpherePoint) = w := by
        rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hε.ne']
        rfl
      have hder : HasDerivAt (fun κ => inwardRadialCutoff (κ / K) *
          U ((2 * Real.pi) • z.2.1, κ, z.2.2)) (ε⁻¹ * waveActualRadial f w) (1 + ε * z.1) := by
        have hf' : HasFDerivAt f (fderiv ℝ f w) (((1 + ε * z.1 - 1) / ε, w.2) :
            InwardSpherePoint) := by
          rw [h₅]
          exact hf.hasFDerivAt
        have h₆ := hf'.comp_hasDerivAt (1 + ε * z.1) hline
        rw [map_smul, smul_eq_mul] at h₆
        exact h₆.congr_of_eventuallyEq (Eventually.of_forall fun κ => (hpt κ).symm)
      rw [waveActualOuter, hder.deriv, waveActualScaled, waveActualLarge, waveActualBase, hκ,
        waveActualVelocity, mul_assoc 2]

/-- The projection to the unit sphere in the space variable. -/
private noncomputable def normalize (z : Outer) : Outer := (z.1, z.2.1, ‖z.2.2‖⁻¹ • z.2.2)

private theorem contDiffAt_normalize {z : Outer} (hz : z.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ normalize z := by
  have h₁ : ContDiffAt ℝ ∞ (fun z : Outer => z.2.2) z := contDiffAt_snd.snd
  exact contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk (((h₁.norm ℝ hz).inv
    (norm_ne_zero_iff.2 hz)).smul h₁))

private noncomputable def radial (y : Space) : ℝ :=
  1 - radialCutoff (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 : ℝ) / 2 < 3 / 4 by norm_num) y

private theorem periodic
    (hU₁ : ∀ θ κ (y : UnitSphere), U (θ + (2 * Real.pi, 0), κ, y) = U (θ, κ, y))
    (hU₂ : ∀ θ κ (y : UnitSphere), U (θ + (0, 2 * Real.pi), κ, y) = U (θ, κ, y)) (i : Fin 2)
    (z : Outer) : radial (z + smallTorusUnit i).2.2 *
      waveActualOuter ε α L v K U (normalize (z + smallTorusUnit i)) =
        radial z.2.2 * waveActualOuter ε α L v K U (normalize z) := by
  have h₀ : (z + smallTorusUnit i).2.2 = z.2.2 := add_zero _
  by_cases hz : z.2.2 = 0
  · have h₁ : radial z.2.2 = 0 := by
      rw [radial, radialCutoff_eq_one _ _ (by rw [hz, norm_zero]; norm_num), sub_self]
    rw [h₀, h₁, zero_mul, zero_mul]
  · let y : UnitSphere := ⟨‖z.2.2‖⁻¹ • z.2.2, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]⟩
    have h₁ : normalize (z + smallTorusUnit i) =
        (z.1, z.2.1 + (if i = 0 then (1, 0) else (0, 1)), (y : Space)) := by
      rw [normalize, h₀]
      exact Prod.ext (add_zero _) rfl
    have h₂ (κ : ℝ) : U ((2 * Real.pi) • (z.2.1 + (if i = 0 then (1, 0) else (0, 1))), κ, y) =
        U ((2 * Real.pi) • z.2.1, κ, y) := by
      rw [smul_add]
      split
      · rw [show (2 * Real.pi) • ((1, 0) : ℝ × ℝ) = (2 * Real.pi, 0) from
          Prod.ext (mul_one _) (mul_zero _)]
        exact hU₁ _ κ y
      · rw [show (2 * Real.pi) • ((0, 1) : ℝ × ℝ) = (0, 2 * Real.pi) from
          Prod.ext (mul_zero _) (mul_one _)]
        exact hU₂ _ κ y
    have h₃ : waveActualOuter ε α L v K U (normalize (z + smallTorusUnit i)) =
        waveActualOuter ε α L v K U (normalize z) := by
      rw [h₁, waveActualOuter]
      simp only [h₂]
      rfl
    rw [h₀, h₃]

/-- Given smoothness of the large coefficient and differentiability of `U` for
`1 - ε^(1/8) < κ ≤ K`, periodicity of `U`, and `ε^(1/8) ≤ 1/2`, the large coefficient extends from
the sphere to a smooth function of the outer variables which is periodic in the angles and has the
support `1/2 ≤ κ ≤ K/2`. -/
theorem exists_smooth_waveActualOuter (hε : 0 < ε) (hε₁ : ε ^ (1 / 8 : ℝ) ≤ 1 / 2) (hK : 0 < K)
    (hR : 0 < R)
    (hU : ∀ w : InwardSpherePoint, ‖w.2.1‖ = R → 1 - ε ^ (1 / 8 : ℝ) < waveActualKappa ε w →
      waveActualKappa ε w ≤ K → DifferentiableAt ℝ (fun w => U (waveActualCover ε R w)) w)
    (h : ∀ w : InwardSpherePoint, ‖w.2.1‖ = R → 1 - ε ^ (1 / 8 : ℝ) < waveActualKappa ε w →
      waveActualKappa ε w ≤ K → ContDiffAt ℝ ∞ (waveActualScaled ε α L v R K U) w)
    (hU₁ : ∀ θ κ (y : UnitSphere), U (θ + (2 * Real.pi, 0), κ, y) = U (θ, κ, y))
    (hU₂ : ∀ θ κ (y : UnitSphere), U (θ + (0, 2 * Real.pi), κ, y) = U (θ, κ, y)) :
    ∃ P₁ : Smooth, (∀ z : Outer, ‖z.2.2‖ = 1 → (P₁ : Outer → ℝ) z = waveActualOuter ε α L v K U z) ∧
      P₁ ∈ smallPeriodic ∧ JoinedRadialSupport (Icc (-(1 / 2) / ε) ((K / 2 - 1) / ε)) P₁ := by
  let F : Outer → ℝ := fun z => radial z.2.2 * waveActualOuter ε α L v K U (normalize z)
  have hrad : ContDiff ℝ ∞ radial := contDiff_const.sub (contDiff_radialCutoff _ _)
  have hn {z : Outer} (hz : z.2.2 ≠ 0) : ‖(normalize z).2.2‖ = 1 := by
    change ‖‖z.2.2‖⁻¹ • z.2.2‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
  have hzero {z : Outer} (hz : z.2.2 = 0) : radial z.2.2 = 0 := by
    rw [radial, radialCutoff_eq_one _ _ (by rw [hz, norm_zero]; norm_num), sub_self]
  have hF : ContDiff ℝ ∞ F := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z.2.2 = 0
    · have h₁ : F =ᶠ[𝓝 z] fun _ => 0 := by
        have h₂ : ∀ᶠ u : Outer in 𝓝 z, ‖u.2.2‖ < 1 / 2 :=
          (continuous_snd.snd.norm).continuousAt.eventually
            (Iio_mem_nhds (by
              change ‖z.2.2‖ < 1 / 2
              rw [hz, norm_zero]
              norm_num))
        filter_upwards [h₂] with u hu
        change radial u.2.2 * _ = 0
        rw [radial, radialCutoff_eq_one _ _ hu.le, sub_self, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq h₁
    · have h₁ : F =ᶠ[𝓝 z] fun u => radial u.2.2 *
          waveActualScaled ε α L v R K U (waveActualScaleCLM R (normalize u)) := by
        have h₂ : ∀ᶠ u : Outer in 𝓝 z, u.2.2 ≠ 0 :=
          (continuous_snd.snd).continuousAt.eventually (isOpen_ne.mem_nhds hz)
        filter_upwards [h₂] with u hu
        change radial u.2.2 * _ = _
        rw [waveActualOuter_eq_scaled hε hK hR hU (hn hu)]
        rfl
      have h₂ : ‖(waveActualScale R (normalize z)).2.1‖ = R := by
        change ‖R • (normalize z).2.2‖ = R
        rw [norm_smul, hn hz, mul_one, Real.norm_of_nonneg hR.le]
      have h₃ : ContDiffAt ℝ ∞ (waveActualScaled ε α L v R K U)
          (waveActualScaleCLM R (normalize z)) := contDiffAt_waveActualScaled hε hK h h₂
      have h₄ : ContDiffAt ℝ ∞ (fun u => waveActualScaleCLM R (normalize u)) z :=
        (waveActualScaleCLM R).contDiff.contDiffAt.comp z (contDiffAt_normalize hz)
      exact ((hrad.contDiffAt.comp z contDiffAt_snd.snd).mul
        (h₃.comp z h₄)).congr_of_eventuallyEq h₁
  refine ⟨⟨F, hF⟩, fun z hz => ?_, fun i z => ?_, fun z hz => ?_⟩
  · have h₁ : normalize z = z := by
      rw [normalize, hz, inv_one, one_smul]
    change radial z.2.2 * waveActualOuter ε α L v K U (normalize z) = _
    rw [h₁, radial, radialCutoff_eq_zero _ _ (by rw [hz]; norm_num), sub_zero, one_mul]
  · exact periodic hU₁ hU₂ i z
  · change radial z.2.2 * waveActualOuter ε α L v K U (normalize z) = 0
    refine mul_eq_zero_of_right _ ?_
    rw [mem_Icc, not_and_or, not_le, not_le, lt_div_iff₀ hε, div_lt_iff₀ hε] at hz
    rcases hz with hz | hz
    · rw [waveActualOuter, waveActualLeft_eq_zero hε, zero_mul]
      change 1 + ε * z.1 ≤ _
      linarith only [hz, hε₁]
    · have h₁ : K / 2 < 1 + ε * z.1 := by linarith only [hz]
      have h₃ : (fun κ => inwardRadialCutoff (κ / K) * U ((2 * Real.pi) • z.2.1, κ,
          (normalize z).2.2)) =ᶠ[𝓝 (1 + ε * z.1)] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds h₁] with κ hκ
        have hκ : K / 2 < κ := hκ
        rw [inwardRadialCutoff_eq_zero ((le_div_iff₀ hK).2 (by linarith only [hκ])), zero_mul]
      rw [waveActualOuter]
      change _ * (1 / _ - 1 / (_ + 2 * deriv (fun κ => inwardRadialCutoff (κ / K) *
        U ((2 * Real.pi) • z.2.1, κ, (normalize z).2.2)) (1 + ε * z.1))) = 0
      rw [h₃.deriv_eq, deriv_const, mul_zero, add_zero]
      exact mul_eq_zero_of_right _ (sub_self _)

end NLW

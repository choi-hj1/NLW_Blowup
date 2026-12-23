module

public import NLW.Acoustic.VanishCloseRayGeomFar
public import NLW.Acoustic.VanishCloseRayGeomExitRound

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The rates of the round coordinates along a controlled ray

(7.12), (7.13) and (7.18) on `-1/4 ≤ κ ≤ A`. At a state of a curve with the velocity of (7.2) the
coefficients and momenta satisfy `RayOuterRates`, and `κ' = -((2
- b) n - v b) / (α ρ)` up to `4 P³ / √α`, with some `ρ`, `1 / P ≤ ρ ≤ P`, where `P = rayRateConst V
C A` (in the paper `ρ` is the radial coefficient `R = 2 G_κ`).

* `hasDerivAt_rayGeomKappa_comp`: the rate of `κ` along a curve.
* `RayGeomPhaseData.curve_rates`: the rates at a state.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayT" => TorusRayPhase Space
local notation "Base" => TorusPhase × Space
local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space
local notation "Seed" => Angles × ℝ × Space

/-- The rate of `κ` along a curve off the center. -/
theorem hasDerivAt_rayGeomKappa_comp {α L : ℝ} (hαL : α * L ≠ 0) {y : ℝ → Space} {u : Space}
    {t : ℝ} (hy : HasDerivAt y u t) (h₀ : y t ≠ 0) :
    HasDerivAt (fun s ↦ rayGeomKappa α L (y s)) (rayGeomKappaRate α L (y t) u) t := by
  have dr := HasFDerivAt.comp_hasDerivAt t (hasFDerivAt_norm_eq_innerSL_sphereNormalize h₀) hy
  exact (hasDerivAt_nullPlaneCoords_snd_unit hαL
    (by positivity : (1 : ℝ) + ‖y t‖ ≠ 0)).comp t dr

/-- The polynomial constant of the rates along rays with controls bounded by `V`. -/
@[expose] def rayRateConst (V C A : ℝ) : ℝ := 14 * (1 + V) * raySlopeConst V C A ^ 4

theorem rayRateConst_bounds {V C A : ℝ} (hV : 0 ≤ V) (hC : 1 ≤ C) (hA : 2 ≤ A) :
    let B := rayOuterConst C A
    1 ≤ raySlopeConst V C A ∧ 1 ≤ rayRateConst V C A ∧ V ≤ rayRateConst V C A ∧
      5 * C * A ≤ rayRateConst V C A ∧ B ^ 2 + (1 + V) * B ≤ rayRateConst V C A := by
  intro B
  have hB := one_le_rayOuterConst hC hA
  have hBB : B ≤ raySlopeConst V C A := rayOuterConst_le_raySlopeConst hV hC hA
  have h₁ : 1 ≤ raySlopeConst V C A := hB.trans hBB
  have hP : 1 ≤ 5 * C * A := by
    have := mul_le_mul hC hA zero_le_two (zero_le_one.trans hC)
    linarith only [this]
  have hPB : 5 * C * A ≤ B := by
    have h₂ : 5 * C * A ≤ (5 * C * A) ^ 8 := le_self_pow₀ hP (by norm_num)
    have h₃ : 0 ≤ (5 * C * A) ^ 8 := by positivity
    change _ ≤ 1300 * (5 * C * A) ^ 8
    linarith only [h₂, h₃]
  set Q := raySlopeConst V C A with hQ
  have h₄ : Q ≤ Q ^ 4 := le_self_pow₀ h₁ (by norm_num)
  have h₅ : Q ^ 2 ≤ Q ^ 4 := pow_le_pow_right₀ h₁ (by norm_num)
  have h₆ : 1 ≤ Q ^ 4 := one_le_pow₀ h₁
  have h₇ : V * 1 ≤ V * Q ^ 4 := by gcongr
  have h₈ : V * Q ≤ V * Q ^ 4 := by gcongr
  have h₉ : B ^ 2 ≤ Q ^ 2 := by gcongr
  have h₁₀ : V * B ≤ V * Q := by gcongr
  have e : rayRateConst V C A = 14 * Q ^ 4 + 14 * (V * Q ^ 4) := by
    rw [rayRateConst]
    ring
  rw [e]
  have hV₄ : 0 ≤ V * Q ^ 4 := by positivity
  refine ⟨h₁, ?_, ?_, ?_, ?_⟩
  · linarith only [h₆, hV₄]
  · linarith only [h₇, h₆, hV₄]
  · linarith only [h₄, hV₄, hPB, hBB, h₆]
  · linarith only [h₄, h₅, h₈, h₉, h₁₀, hBB, hV₄, h₆]

private theorem abs_Cr_le {Ω : Angles} {f : Base → ℝ} {α L C A : ℝ} {G : Profile → ℝ}
    {p : TorusPhase} {y : Space} (h : RayGeomChartAt Ω f α L (5 * C * A) G p y)
    (hD : ⟪y, pathOuterGradient (rayGeomJet f (p, y)) y⟫_ℝ ≠ 0) :
    |(rayGeomPacketJet α (nullSphereRadius (α * L)) Ω f (p, y)).Cr| ≤ rayOuterConst C A / α := by
  have hα := h.α_pos
  have hP := h.one_le
  have hP₀ := one_pos.trans_le hP
  obtain ⟨-, h₁, -⟩ := h.radial_jet hD
  have hb := h.bounds
  rw [rayOuterConst]
  set P := 5 * C * A
  set j := rayGeomPacketJet α (nullSphereRadius (α * L)) Ω f (p, y)
  set q : Profile := (0, rayGeomKappa α L y, (sphereNormalize y : Space))
  have hR : 0 < phaseGraphRadial G q := (one_div_pos.mpr hP₀).trans_le hb.radial_lower
  have h₂ : |fderiv ℝ (phaseGraphRadial G) q (0, 1, 0) / (2 * α * phaseGraphRadial G q ^ 3)| ≤
      P ^ 4 / α := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * α * phaseGraphRadial G q ^ 3),
      div_le_div_iff₀ (by positivity) hα]
    have g₁ : 1 ≤ P * phaseGraphRadial G q := by
      have := mul_le_mul_of_nonneg_left hb.radial_lower hP₀.le
      rwa [mul_one_div, div_self hP₀.ne'] at this
    have g₂ : 1 ≤ (P * phaseGraphRadial G q) ^ 3 := one_le_pow₀ g₁
    have g₃ := mul_le_mul_of_nonneg_left g₂ (by positivity : 0 ≤ 2 * α * P)
    have g₄ := mul_le_mul_of_nonneg_right hb.radial_radial hα.le
    have g₅ : 0 < α * P := by positivity
    calc _ ≤ P * α := g₄
      _ ≤ 2 * α * P * 1 := by linarith only [g₅]
      _ ≤ _ := g₃
      _ = _ := by ring
  have h₃ := abs_add_le (j.Cr - fderiv ℝ (phaseGraphRadial G) q (0, 1, 0) /
    (2 * α * phaseGraphRadial G q ^ 3)) (fderiv ℝ (phaseGraphRadial G) q (0, 1, 0) /
      (2 * α * phaseGraphRadial G q ^ 3))
  rw [sub_add_cancel] at h₃
  have h₄ : 400 * P ^ 7 ≤ 400 * P ^ 8 / α := by
    refine le_trans ?_ (le_div_self (by positivity) hα h.α_lt.le)
    gcongr
    norm_num
  have h₅ : P ^ 4 / α ≤ P ^ 8 / α := by
    gcongr
    norm_num
  have e : 1300 * P ^ 8 / α = 400 * P ^ 8 / α + 900 * (P ^ 8 / α) := by ring
  have h₆ : 0 ≤ P ^ 8 / α := by positivity
  rw [e]
  linarith only [h₁, h₂, h₃, h₄, h₅, h₆]

/-- The part of the rate of `κ` which is not carried by `r`. -/
private theorem abs_kappaRate_add_le {α P v κ' r' ρ g : ℝ} {W Y : Space} (hα : 0 < α)
    (hα₁ : α ≤ 1) (hP : 1 ≤ P) (hρ : 1 / P ≤ ρ) (hv : |v| ≤ P) (hg : |g| ≤ P) (hW : ‖W‖ ≤ P)
    (hY : ‖Y‖ ≤ P / √α) (h : κ' = -(r' / α + 2 * (-v * g) + 2 * ⟪W, Y⟫_ℝ) / ρ) :
    |κ' + r' / (α * ρ)| ≤ 4 * P ^ 3 / √α := by
  have hP₀ := one_pos.trans_le hP
  have hρ₀ : 0 < ρ := (one_div_pos.mpr hP₀).trans_le hρ
  have ha : 0 < √α := Real.sqrt_pos.mpr hα
  have ha₁ : √α ≤ 1 := Real.sqrt_le_one.mpr hα₁
  have e : κ' + r' / (α * ρ) = (2 * (v * g) - 2 * ⟪W, Y⟫_ℝ) / ρ := by
    rw [h]
    field_simp
    ring
  have h₁ : |v * g| ≤ P * P := by
    rw [abs_mul]
    exact mul_le_mul hv hg (abs_nonneg _) hP₀.le
  have h₂ : |⟪W, Y⟫_ℝ| ≤ P * (P / √α) :=
    (abs_real_inner_le_norm W Y).trans (mul_le_mul hW hY (norm_nonneg _) hP₀.le)
  have h₃ : P * P ≤ P * (P / √α) :=
    mul_le_mul_of_nonneg_left (le_div_self hP₀.le ha ha₁) hP₀.le
  have h₄ : |2 * (v * g) - 2 * ⟪W, Y⟫_ℝ| ≤ 4 * (P * (P / √α)) := by
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃]
  have h₅ : 1 ≤ P * ρ := by
    have := mul_le_mul_of_nonneg_left hρ hP₀.le
    rwa [mul_one_div, div_self hP₀.ne'] at this
  rw [e, abs_div, abs_of_pos hρ₀, div_le_iff₀ hρ₀]
  have h₆ : 0 ≤ 4 * (P * (P / √α)) := by positivity
  have h₇ := mul_le_mul_of_nonneg_left h₅ h₆
  have e₁ : 4 * P ^ 3 / √α * ρ = 4 * (P * (P / √α)) * (P * ρ) := by ring
  rw [e₁]
  linarith only [h₄, h₇]

private theorem abs_jetCosine_le_one (j : PacketRayJet Space) (hC : 0 ≤ j.C) (α : ℝ)
    (p : ℝ × Space) : |j.cosine α p| ≤ 1 := by
  change |rayFiberRho α j.b j.U p / √(rayFiberRho α j.b j.U p ^ 2 + j.C * ‖p.2‖ ^ 2)| ≤ 1
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_one_of_le₀ (Real.abs_le_sqrt (le_add_of_nonneg_right (by positivity)))
    (Real.sqrt_nonneg _)

variable {R : ℝ} {ι : Type*} {S : GraphJoinPlateauLimitSymbols R} {f : Base → ℝ}
  {q α L K ε Λ d C c δ V v A : ℝ} {rate : Angles}
  {center : ι → Metric.sphere (0 : Space) (nullSphereRadius (α * L))} {Gc : Seed → ℝ}

/-- The rates of the round coordinates at a state of a curve with the velocity of (7.2), for a
control bounded by `V`: the coefficients and momenta, the magnitude, the cosine and `κ`. -/
theorem RayGeomPhaseData.curve_rates
    (hd : RayGeomPhaseData S f q α L K ε Λ d C c rate center Gc)
    (h : RayGeomRange α L K ε Λ C c A) (hδ : |δ| ≤ 1) (hv : |v| ≤ V)
    {Γ : ℝ → RayT} (hΓp : ∀ t, (Γ t).1 ∈ torusPhaseSet)
    (dΓ : HasDerivAt Γ (torusRayVelocity S.k S.mom S.Ω δ (Γ 0) v) 0)
    (hx : (Γ 0).2.1 ∈ closedBall (0 : Space) R)
    (hκ : rayGeomKappa α L (Γ 0).2.1 ≤ A) (hk : 0 < S.k (Γ 0)) :
    let P := rayRateConst V C A
    ∃ (b Cf τ s N : ℝ → ℝ) (Cr b' S' N' x e κ' ρ : ℝ),
      RayOuterRates α P v b Cf τ s N 0 Cr b' S' N' x e ∧
      ((fun t ↦ S.k (Γ t)) =ᶠ[𝓝 0]
        fun t ↦ √(((2 - b t) * τ t - √α * s t) ^ 2 + Cf t * N t)) ∧
      ((fun t ↦ S.pathCosine (pathOuterCoordinate f) (Γ t)) =ᶠ[𝓝 0]
        fun t ↦ ((2 - b t) * τ t - √α * s t) /
          √(((2 - b t) * τ t - √α * s t) ^ 2 + Cf t * N t)) ∧
      HasDerivAt (fun t ↦ rayGeomKappa α L (Γ t).2.1) κ' 0 ∧ 1 / P ≤ ρ ∧ ρ ≤ P ∧
      |κ' + ((2 - b 0) * S.pathCosine (pathOuterCoordinate f) (Γ 0) - v * b 0) / (α * ρ)| ≤
        4 * P ^ 3 / √α := by
  intro P
  let J := nullSphereRadius (α * L)
  have hJ : 0 < J := h.radius_pos
  have hα := h.α_pos
  have hV : 0 ≤ V := (abs_nonneg v).trans hv
  have hC := h.one_le_C
  set x₀ := Γ 0 with hx₀def
  have hp : x₀.1 ∈ torusPhaseSet := hΓp 0
  have hx₀ := h.ne_zero hκ
  have hxq : x₀.2.1 ∈ closedBall (0 : Space) q := closedBall_subset_closedBall hd.radius_lt.le hx
  have hxb : x₀.2.1 ∈ ball (0 : Space) q := closedBall_subset_ball hd.radius_lt hx
  have hD := (hd.symbols.outer_pos hp hxq hx₀).ne'
  obtain ⟨hB₁, hP₁, hVP, hP₀P, hBP⟩ := rayRateConst_bounds hV hC h.two_le
  change 1 ≤ P at hP₁
  change V ≤ P at hVP
  change 5 * C * A ≤ P at hP₀P
  -- the coefficients at the state
  have hκ' : rayGeomKappa α L x₀.2.1 ∈ Icc (-(1 / 4 : ℝ)) A :=
    ⟨hd.kappa_ge hα h.L_pos h.αL_lt hx, hκ⟩
  obtain ⟨θ, hθ⟩ := hd.bounds.chartAt hd.symbols.smooth hd.chart hα h.α_lt h.L_pos h.L_le
    h.core h.radius hC h.one_le_Λ h.ε_pos.le h.ε_le h.two_le h.le_K h.small hp
  have hc := hθ x₀.2.1 hκ'
  obtain ⟨hj, -⟩ := hd.bounds.outerCoeff hc hD hC h.one_le_Λ h.width h.ε_le h.two_le h.le_K hκ'
  set B₀ := rayOuterConst C A with hB₀
  set B := raySlopeConst V C A with hBdef
  have hBB : B₀ ≤ B := rayOuterConst_le_raySlopeConst hV hC h.two_le
  have hB₀₁ : 1 ≤ B₀ := one_le_rayOuterConst hC h.two_le
  have hB₀p := one_pos.trans_le hB₀₁
  -- the equations
  obtain ⟨dr, dτ, dy, dη, d₁, d₂, d₃, d₄, hdr, hmot, hforce⟩ :=
    hd.symbols.round_equations hα hJ dΓ hp hxb hx₀ hk
  set vel := torusRayVelocity S.k S.mom S.Ω δ x₀ v with hvel
  set j := rayGeomStateJet α J S.Ω f x₀ with hjdef
  set Q := rayGeomMomenta α J f x₀ with hQdef
  have hmag : j.magnitude α Q = S.k x₀ := hd.symbols.magnitude_state hα hJ hp hxq hx₀
  have hcos : j.cosine α Q = S.pathCosine (pathOuterCoordinate f) x₀ :=
    hd.symbols.cosine_state hα hJ hp hxq hx₀
  -- the velocity in the base
  let z : ℝ → Base := fun t ↦ ((Γ t).1, (Γ t).2.1)
  have hvel₁ : vel.1 = -v • torusAngularVelocity S.Ω x₀.1 := by
    rw [hvel, torusRayVelocity_apply]
  have dz : HasDerivAt z (-v • torusAngularVelocity S.Ω x₀.1, vel.2.1) 0 := by
    have : HasDerivAt z (vel.1, vel.2.1) 0 := dΓ.fst.prodMk dΓ.snd.fst
    rwa [hvel₁] at this
  have chain {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {g : Base → X}
      (hg : DifferentiableAt ℝ g (x₀.1, x₀.2.1)) :
      HasDerivAt (fun t ↦ g (z t)) (fderiv ℝ g (x₀.1, x₀.2.1)
        (-v • torusAngularVelocity S.Ω x₀.1, vel.2.1)) 0 :=
    (show HasFDerivAt g (fderiv ℝ g (x₀.1, x₀.2.1)) (z 0) from hg.hasFDerivAt).comp_hasDerivAt
      (0 : ℝ) dz
  obtain ⟨gB, gU, gC⟩ := contDiffAt_rayGeom_coefficients α J S.Ω hd.symbols.smooth
    (z := (x₀.1, x₀.2.1)) hx₀ (hd.symbols.radicand_pos hp hxq).ne'
  have dB := chain (gB.differentiableAt (by norm_num))
  have dU := chain (gU.differentiableAt (by norm_num))
  have dC := chain (gC.differentiableAt (by norm_num))
  have hchart := (contDiffAt_rayGeomChart J hd.symbols.smooth (z := (x₀.1, x₀.2.1))
    hx₀).differentiableAt (by norm_num)
  have dch := chain hchart
  have hr' : fderiv ℝ (pathOuterCoordinate f) (x₀.1, x₀.2.1)
      (-v • torusAngularVelocity S.Ω x₀.1, vel.2.1) = dr := by
    have := chain (g := pathOuterCoordinate f) hchart.fst
    exact this.unique d₁
  have hy' : rayGeomAngleRate J x₀.2.1 vel.2.1 = dy := by
    have h₀ : HasDerivAt (fun t ↦ (J * ‖(Γ t).2.1‖⁻¹) • (Γ t).2.1)
      (fderiv ℝ (rayGeomChart J f) (x₀.1, x₀.2.1)
        (-v • torusAngularVelocity S.Ω x₀.1, vel.2.1)).2 0 := dch.snd
    have h₁ := h₀.unique d₂
    rw [fderiv_rayGeomChart J hd.symbols.smooth hx₀] at h₁
    exact h₁
  -- the bounds of the velocity
  have hkj : 0 < j.magnitude α Q := by rwa [hmag]
  obtain ⟨hvelj, -, -⟩ := PacketRayJet.eq_of_hamiltonian_pairings hα hkj hmot hforce
  have hAdj : ‖j.Uy.adjoint‖ ≤ B₀ := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact hj.Uy_le
  obtain ⟨-, -, -, hYb, -, -⟩ := packet_ray_pointwise_bounds_of_control
    j.Uy.adjoint Q hα h.α_lt.le (one_pos.trans_le h.one_le_Λ) hB₀₁ hV hδ hv hj.b_le hj.b_sub
    hj.C_lower hj.C_upper hj.U_le hj.Cy_le hj.byy_le hAdj hj.br_le hj.Ur_le hkj
  have hdy : ‖rayGeomAngleRate J x₀.2.1 vel.2.1‖ ≤ (B₀ ^ 2 + (1 + V) * B₀) / √α := by
    rw [hy', hvelj]
    exact hYb
  have hcP : 1 ≤ 5 * C * A := hc.one_le
  have hb₀ : 1 / 2 ≤ j.b := by
    have h₁ : |j.b - 1| ≤ 10 * α * (5 * C * A) ^ 3 := hc.values.1
    have h₂ : α * (5 * C * A) ^ 3 ≤ α * (5 * C * A) ^ 6 := by
      gcongr
      norm_num
    linarith only [(abs_le.mp h₁).1, h.small, h₂]
  have hb₁ : j.b ≤ 3 / 2 := hj.b_le
  have hn₁ : |S.pathCosine (pathOuterCoordinate f) x₀| ≤ 1 := by
    rw [← hcos]
    exact abs_jetCosine_le_one j ((one_div_pos.mpr hB₀p).le.trans hj.C_lower) α Q
  have hdr' : |fderiv ℝ (pathOuterCoordinate f) (x₀.1, x₀.2.1)
      (-v • torusAngularVelocity S.Ω x₀.1, vel.2.1)| ≤ 3 + 2 * V := by
    rw [hr', hdr, hcos]
    have h₁ : |(2 - j.b) * S.pathCosine (pathOuterCoordinate f) x₀| ≤ 2 * 1 := by
      rw [abs_mul]
      gcongr
      rw [abs_le]
      constructor <;> linarith only [hb₀, hb₁]
    have h₂ : |v * j.b| ≤ V * 2 := by
      rw [abs_mul]
      gcongr
      rw [abs_le]
      constructor <;> linarith only [hb₀, hb₁]
    have h₃ := abs_sub ((2 - j.b) * S.pathCosine (pathOuterCoordinate f) x₀) (v * j.b)
    linarith only [h₁, h₂, h₃]
  obtain ⟨e₁, e₂, e₃⟩ := rayGeom_far_rates hc hD hC h.two_le hv hdr' hdy
  rw [hr'] at e₂
  have hB₀Λ : B₀ / Λ ≤ B := (div_le_self hB₀p.le h.one_le_Λ).trans hBB
  have hCr : |j.Cr| ≤ B / α := by
    refine le_trans ?_ (div_le_div_of_nonneg_right hBB hα.le)
    exact abs_Cr_le hc hD
  have hyU : ⟪rayGeomSphere J x₀, rayGeomU J S.Ω f (x₀.1, x₀.2.1)⟫_ℝ = 0 := by
    rw [rayGeomSphere, real_inner_smul_left, rayGeomU, rayGeomDrift, real_inner_smul_right,
      inner_rayGeomTangent hx₀, mul_zero, mul_zero]
  have hyη : ⟪rayGeomSphere J x₀, Q.2⟫_ℝ = 0 := by
    rw [rayGeomSphere, real_inner_smul_left, hQdef]
    change _ * ⟪x₀.2.1, rayGeomEta α J f x₀⟫_ℝ = 0
    rw [inner_rayGeomEta α J hD, mul_zero]
  have hBα := mul_le_mul_of_nonneg_right hBB hα.le
  have hdC : HasDerivAt (fun t ↦ rayGeomC α J S.Ω f (z t))
      (j.Cr * ((2 - j.b) * j.cosine α Q - v * j.b) + (fderiv ℝ (rayGeomC α J S.Ω f)
        (x₀.1, x₀.2.1) (-v • torusAngularVelocity S.Ω x₀.1, vel.2.1) - j.Cr * dr)) 0 := by
    refine dC.congr_deriv ?_
    rw [← hdr]
    ring
  obtain ⟨S', N', x, hrates⟩ := round_rayOuterRates (δ := δ) (B := B) (V := V) (v := v) (J := J)
    (t := 0) (j := j) (y := rayGeomSphere J x₀) (b := fun t ↦ rayGeomB S.Ω f (z t))
    (C := fun t ↦ rayGeomC α J S.Ω f (z t)) (U := fun t ↦ rayGeomU J S.Ω f (z t))
    (τ := fun t ↦ rayGeomTau f (Γ t)) (η := fun t ↦ rayGeomEta α J f (Γ t))
    hα h.α_lt.le hB₁ hδ hv rfl rfl rfl (by linarith only [hb₀] : (0 : ℝ) ≤ j.b) hb₁
    (hj.b_sub.trans hBα) ((one_div_le_one_div_of_le hB₀p hBB).trans hj.C_lower)
    (hj.C_upper.trans hBB) (hj.U_le.trans hBB) (hj.Cy_le.trans hB₀Λ) (hj.byy_le.trans hBα)
    (hj.Uy_le.trans hBB) (hj.br_le.trans hBB)
    (hj.Ur_le.trans (div_le_div_of_nonneg_right hBB hα.le)) hCr hyU hyη hkj dB e₁ dU e₃ hdC e₂
    d₃ d₄ hmot hforce
  -- the state along the curve
  have hΓc : ContinuousAt (fun t ↦ (Γ t).2.1) 0 := (HasDerivAt.continuousAt dΓ).snd.fst
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (Γ t).2.1 ∈ ball (0 : Space) q ∧ (Γ t).2.1 ≠ 0 :=
    (hΓc.eventually (isOpen_ball.mem_nhds hxb)).and (hΓc.eventually_ne hx₀)
  have hρ (t : ℝ) : rayFiberRho α (rayGeomB S.Ω f (z t)) (rayGeomU J S.Ω f (z t))
      (rayGeomTau f (Γ t), rayGeomEta α J f (Γ t)) =
        (2 - rayGeomB S.Ω f (z t)) * rayGeomTau f (Γ t) -
          √α * ⟪rayGeomU J S.Ω f (z t), rayGeomEta α J f (Γ t)⟫_ℝ := rayFiberRho_apply _ _ _ _
  have hK (t : ℝ) : (rayGeomStateJet α J S.Ω f (Γ t)).magnitude α (rayGeomMomenta α J f (Γ t)) =
      √(((2 - rayGeomB S.Ω f (z t)) * rayGeomTau f (Γ t) -
        √α * ⟪rayGeomU J S.Ω f (z t), rayGeomEta α J f (Γ t)⟫_ℝ) ^ 2 +
          rayGeomC α J S.Ω f (z t) * ‖rayGeomEta α J f (Γ t)‖ ^ 2) := by
    rw [← hρ]
    rfl
  -- the rate of `κ`
  have hy₀ : HasDerivAt (fun t ↦ (Γ t).2.1) vel.2.1 0 := dΓ.snd.fst
  have dκ := hasDerivAt_rayGeomKappa_comp (mul_pos hα h.L_pos).ne' hy₀ hx₀
  have hrate := hc.kappaRate_eq (-v) vel.2.1
  have hbd := hc.bounds
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, phaseGraphRadial (rayGeomSlice rate θ Gc)
    (0, rayGeomKappa α L x₀.2.1, (sphereNormalize x₀.2.1 : Space)), hrates, ?_, ?_, dκ,
    (one_div_le_one_div_of_le (one_pos.trans_le hcP) hP₀P).trans hbd.radial_lower,
    hbd.radial_upper.trans hP₀P, ?_⟩
  · filter_upwards [hev] with t ht
    rw [← hK t]
    exact (hd.symbols.magnitude_state hα hJ (hΓp t) (ball_subset_closedBall ht.1) ht.2).symm
  · filter_upwards [hev] with t ht
    rw [← hK t, ← hρ t]
    exact (hd.symbols.cosine_state hα hJ (hΓp t) (ball_subset_closedBall ht.1) ht.2).symm
  · change rayGeomKappaRate α L x₀.2.1 vel.2.1 = -(fderiv ℝ (pathOuterCoordinate f)
      (x₀.1, x₀.2.1) (-v • torusAngularVelocity S.Ω x₀.1, vel.2.1) / α + _ + _) / _ at hrate
    rw [hr', hdr, hcos] at hrate
    change |rayGeomKappaRate α L x₀.2.1 vel.2.1 + ((2 - j.b) * _ - v * j.b) / _| ≤ _
    exact abs_kappaRate_add_le hα h.α_lt.le hP₁ ((one_div_le_one_div_of_le
      (one_pos.trans_le hcP) hP₀P).trans hbd.radial_lower) (hv.trans hVP) (hbd.slow.trans hP₀P)
      (hbd.angular.trans hP₀P) (hdy.trans (div_le_div_of_nonneg_right hBP (Real.sqrt_nonneg _)))
      hrate

end NLW

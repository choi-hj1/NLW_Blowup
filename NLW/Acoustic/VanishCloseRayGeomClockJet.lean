module

public import NLW.Acoustic.VanishCloseRayGeomPacket

import NLW.Acoustic.VanishCloseRayGeomClock
import all NLW.Acoustic.VanishCloseRayGeomRates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The clock coefficient at a point of the outer region

(7.17) and Section 7.7: the value `b = 1 - α (G_a + κ R / 2) + …` and the derivative `2 b_r = 1 + κ
R_κ / R + R_a / R + …` in the null radial coordinate. The remainders are of size `α ‖∇G‖²`, `‖∇G‖`
and `α` times powers of the bound `P` of the profile jets.

* `RayGeomChartAt.clock_value`: the value.
* `RayGeomChartAt.clock_radial`: the radial derivative.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Base" => TorusPhase × Space
local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space

/-- The coefficient `b` of the profile along a displacement `(c, u)` of `(a, y)`. -/
theorem RayProfileBounds.clock {α L P : ℝ} {y : Space} {G : Profile → ℝ}
    (h : RayProfileBounds (nullSphereRadius (α * L)) P G (rayGeomKappa α L y)
      (sphereNormalize y)) (hα : 0 < α) (hL : 0 < L) (hL₁ : L ≤ 1)
    (hJ : 1 ≤ nullSphereRadius (α * L)) (hP : 1 ≤ P) (hs : 100 * (α * P ^ 6) ≤ 1) (hy : y ≠ 0)
    {v₀ : ℝ} (hv₀ : 0 ≤ v₀) (hv₁ : v₀ ≤ 1)
    (hV : ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) G 0 (rayGeomKappa α L y)
      (sphereNormalize y)‖ ≤ v₀) (c : ℝ) (u : Space) :
    let κ := rayGeomKappa α L y
    let n := sphereNormalize y
    let κ' := rayGeomKappaRate α L y u
    let Y := rayGeomAngleRate (nullSphereRadius (α * L)) y u
    let p : Profile := (0, κ, (n : Space))
    let R := phaseGraphRadial G p
    let Ga := fun q ↦ fderiv ℝ G q (1, 0, 0)
    let R' := c * fderiv ℝ (phaseGraphRadial G) p (1, 0, 0) +
      κ' * fderiv ℝ (phaseGraphRadial G) p (0, 1, 0) +
        ⟪phaseGraphAngularGradient (nullSphereRadius (α * L)) (phaseGraphRadial G) 0 κ n, Y⟫_ℝ
    let G' := c * fderiv ℝ Ga p (1, 0, 0) + κ' * fderiv ℝ Ga p (0, 1, 0) +
        ⟪phaseGraphAngularGradient (nullSphereRadius (α * L)) Ga 0 κ n, Y⟫_ℝ
    let c₁ := fun s : ℝ ↦ outerGraphCoefficients α L G (0 + s * c) (rayGeomKappa α L (y + s • u))
      (sphereNormalize (y + s • u))
    let σ := |c| + |κ'| + ‖Y‖
    |(outerGraphCoefficients α L G 0 κ n).1 - 1 + α * (Ga p + κ * R / 2)| ≤
        α * P * v₀ ^ 2 + 12 * α ^ 2 * P ^ 6 ∧
      ∃ b' : ℝ, HasDerivAt (fun s ↦ (c₁ s).1) b' 0 ∧
        |b' + α * (G' + (κ' * R + κ * R') / 2)| ≤
          10 * α * P ^ 3 * v₀ * σ + 320 * α ^ 2 * P ^ 8 * σ := by
  intro κ n κ' Y p R Ga R' G' c₁ σ
  set J := nullSphereRadius (α * L) with hJdef
  have hαL := mul_pos hα hL
  have hJ₀ : 0 < J := one_pos.trans_le hJ
  have hσ : 0 ≤ σ := by positivity
  obtain ⟨hg₁, hR₁⟩ := differentiableAt_profile_first h.regular
  have z₀ : (0 : ℝ) + 0 * c = 0 := by ring
  have z₁ : y + (0 : ℝ) • u = y := by rw [zero_smul, add_zero]
  have z₂ : rayGeomPoint α L (0 + 0 * c, y + (0 : ℝ) • u) = p := by rw [z₀, z₁]; rfl
  have dg := hasDerivAt_rayGeomPoint_scalar (α := α) (L := L) (a := 0) hαL.ne' hJ₀.ne' hy c u hg₁
  have dR := hasDerivAt_rayGeomPoint_scalar (α := α) (L := L) (a := 0) hαL.ne' hJ₀.ne' hy c u hR₁
  have dV := hasDerivAt_rayGeomPoint_angular (α := α) (L := L) (a := 0) hαL.ne' hJ₀.ne' hy c u
    h.regular
  have dκ : HasDerivAt (fun s : ℝ ↦ rayGeomKappa α L (y + s • u)) κ' 0 :=
    (hasDerivAt_rayGeomPoint (α := α) (L := L) hαL.ne' hJ₀.ne' hy 0 c u).snd.fst
  have hYn : ⟪(n : Space), Y⟫_ℝ = 0 := inner_rayGeomAngleRate hy
  have hS : P * σ ≤ 2 * P * σ := by
    have := mul_nonneg (zero_le_one.trans hP) hσ
    linarith only [this]
  have hP₀ : 0 < P := one_pos.trans_le hP
  have bV : ‖c • phaseGraphAngularGradient J (fun q ↦ fderiv ℝ G q (1, 0, 0)) 0 κ n +
      (κ' / 2) • phaseGraphAngularGradient J (phaseGraphRadial G) 0 κ n +
        rayGeomHess J G 0 κ n Y‖ ≤ 2 * P * σ := by
    have hH := norm_rayGeomHess_le hJ₀ hP₀.le h.regular h.hess hYn
    have hq : ‖phaseGraphAngularGradient J G 0 κ n‖ / J ≤ P :=
      (div_le_self (norm_nonneg _) hJ).trans h.angular
    have hH' : ‖rayGeomHess J G 0 κ n Y‖ ≤ 2 * P * ‖Y‖ := hH.trans (by
      gcongr
      linarith only [hq])
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) hH').trans ?_)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_two]
    have e₁ := mul_le_mul_of_nonneg_left h.angular_slow (abs_nonneg c)
    have e₂ := mul_le_mul_of_nonneg_left h.angular_radial (by positivity : 0 ≤ |κ'| / 2)
    have e₃ := mul_nonneg hP₀.le (abs_nonneg c)
    have e₄ := mul_nonneg hP₀.le (abs_nonneg κ')
    change _ ≤ 2 * P * (|c| + |κ'| + ‖Y‖)
    linarith only [e₁, e₂, e₃, e₄]
  have hbase : |κ'| ≤ 2 * P * σ := by
    have e₁ : |κ'| ≤ σ := by
      change |κ'| ≤ |c| + |κ'| + ‖Y‖
      linarith only [abs_nonneg c, norm_nonneg Y]
    have e₂ : σ ≤ P * σ := le_mul_of_one_le_left hσ hP
    linarith only [e₁, e₂, hS]
  have hsr : |fderiv ℝ (fun q ↦ fderiv ℝ G q (1, 0, 0)) p (0, 1, 0)| ≤ P := by
    rw [fderiv_slow_radial h.regular, abs_div, abs_two]
    have := h.radial_slow
    linarith only [this, hP₀]
  have key := ray_clock_curve (lam := α * L) (P := P) (S := 2 * P * σ) (t := 0) (v₀ := v₀) hα hαL
    (mul_le_of_le_one_right hα.le hL₁) hP hs
    (by rw [z₂]; exact h.slow) (by rw [z₂]; exact h.radial_lower)
    (by rw [z₂]; exact h.radial_upper) (by rw [z₁]; exact h.kappa) hv₀ hv₁
    (by rw [z₀, z₁]; exact hV)
    ((abs_rate_le h.slow_slow hsr h.angular_slow rfl).trans hS)
    ((abs_rate_le h.radial_slow h.radial_radial h.angular_radial rfl).trans hS) hbase bV
    dg dR dκ dV
  dsimp only at key
  obtain ⟨k₁, b', d₁, k₂⟩ := key
  rw [z₀, z₁] at k₁ k₂
  refine ⟨k₁, b', d₁, k₂.trans_eq ?_⟩
  ring

namespace RayGeomChartAt

variable {Ω : Angles} {f : Base → ℝ} {α L P : ℝ} {G : Profile → ℝ} {p : TorusPhase} {y : Space}
  (h : RayGeomChartAt Ω f α L P G p y) {v₀ : ℝ} (hv₀ : 0 ≤ v₀) (hv₁ : v₀ ≤ 1)
  (hV : ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) G 0 (rayGeomKappa α L y)
    (sphereNormalize y)‖ ≤ v₀)
include h hv₀ hv₁ hV

/-- (7.17), the value: `b = 1 - α (G_a + κ R / 2) + O(α ‖∇G‖² + α²)`. -/
theorem clock_value :
    let q : Profile := (0, rayGeomKappa α L y, (sphereNormalize y : Space))
    |rayGeomB Ω f (p, y) - 1 + α * (fderiv ℝ G q (1, 0, 0) +
      rayGeomKappa α L y * phaseGraphRadial G q / 2)| ≤ α * P * v₀ ^ 2 + 12 * α ^ 2 * P ^ 6 := by
  have h₁ := (h.bounds.clock h.α_pos h.L_pos h.L_le h.one_le_radius h.one_le h.small
    h.ne_zero hv₀ hv₁ hV 0 0).1
  have e₁ := h.eventuallyEq.1.self_of_nhds
  simp only [rayGeomOrbit_zero] at e₁
  intro q
  rw [e₁]
  exact h₁

/-- The radial derivative of `b` in the null coordinate: `2 b_r = 1 + κ R_κ / R + R_a / R` up to
`O(‖∇G‖ + α)`, the last identity in the proof of (7.33). -/
theorem clock_radial (hD : ⟪y, pathOuterGradient (rayGeomJet f (p, y)) y⟫_ℝ ≠ 0) :
    let q : Profile := (0, rayGeomKappa α L y, (sphereNormalize y : Space))
    let R := phaseGraphRadial G
    |2 * (rayGeomPacketJet α (nullSphereRadius (α * L)) Ω f (p, y)).br -
      (1 + rayGeomKappa α L y * fderiv ℝ R q (0, 1, 0) / R q + fderiv ℝ R q (1, 0, 0) / R q)| ≤
        20 * P ^ 4 * v₀ + 640 * α * P ^ 9 := by
  intro q R
  set J := nullSphereRadius (α * L) with hJ
  set u := rayGeomLift J f (p, y) (1, 0) with hu
  obtain ⟨h₁, h₂⟩ := h.lift_rates hD 1 0
  have hT : rayGeomTangent y 0 = 0 := by
    rw [rayGeomTangent, inner_zero_right, zero_div, zero_smul, sub_zero]
  rw [hT] at h₂
  have hα := h.α_pos
  have hP : 0 < P := one_pos.trans_le h.one_le
  have hR : 0 < R q := (div_pos one_pos hP).trans_le h.bounds.radial_lower
  have hκ := h.abs_kappaRate_le 0 u
  have hκ₁ := h.kappaRate_eq 0 u
  obtain ⟨-, b', d₁, hb'⟩ := h.bounds.clock h.α_pos h.L_pos h.L_le h.one_le_radius h.one_le
    h.small h.ne_zero hv₀ hv₁ hV 0 u
  dsimp only at hκ hκ₁ hb'
  rw [← hJ, h₂] at hκ hκ₁ hb'
  rw [zero_smul, h₁] at hκ hκ₁
  simp only [abs_zero, mul_zero, zero_mul, add_zero, zero_add, norm_zero, inner_zero_right,
    abs_one] at hκ hκ₁ hb'
  have hκ₂ : rayGeomKappaRate α L y u = -(1 / α) / R q := hκ₁
  -- the derivative along the lift
  have hbr : (rayGeomPacketJet α J Ω f (p, y)).br = b' := by
    have hF := h.differentiableAt.1
    have hF' : DifferentiableAt ℝ (rayGeomB Ω f) (rayGeomOrbit Ω p (0, y)) := by
      rwa [rayGeomOrbit_zero]
    have d := hasDerivAt_along (F := rayGeomB Ω f ∘ rayGeomOrbit Ω p)
      (hF'.comp ((0 : ℝ), y) (hasFDerivAt_rayGeomOrbit Ω p (0, y)).differentiableAt) 0 u
    rw [fderiv_comp_rayGeomOrbit hF', zero_smul] at d
    exact (d.congr_of_eventuallyEq (((tendsto_along y 0 u).eventually h.eventuallyEq.1).mono
      fun _ h ↦ h.symm)).unique d₁
  rw [hbr]
  have hsr := fderiv_slow_radial h.bounds.regular
  rw [hsr, hκ₂] at hb'
  have e : 2 * b' - (1 + rayGeomKappa α L y * fderiv ℝ R q (0, 1, 0) / R q +
      fderiv ℝ R q (1, 0, 0) / R q) =
        2 * (b' + α * (-(1 / α) / R q * (fderiv ℝ R q (1, 0, 0) / 2) +
          (-(1 / α) / R q * R q + rayGeomKappa α L y *
            (-(1 / α) / R q * fderiv ℝ R q (0, 1, 0))) / 2)) := by
    field_simp
    ring
  rw [e, abs_mul, abs_two]
  have hκ₃ : |-(1 / α) / R q| ≤ P * (1 / α) := by rw [← hκ₂]; exact hκ
  have h₅ : 10 * α * P ^ 3 * v₀ * |-(1 / α) / R q| ≤ 10 * P ^ 4 * v₀ := by
    calc _ ≤ 10 * α * P ^ 3 * v₀ * (P * (1 / α)) := by gcongr
      _ = _ := by field_simp
  have h₆ : 320 * α ^ 2 * P ^ 8 * |-(1 / α) / R q| ≤ 320 * α * P ^ 9 := by
    calc _ ≤ 320 * α ^ 2 * P ^ 8 * (P * (1 / α)) := by gcongr
      _ = _ := by field_simp
  have h₇ := hb'.trans (add_le_add h₅ h₆)
  refine (mul_le_mul_of_nonneg_left h₇ zero_le_two).trans_eq ?_
  ring

end RayGeomChartAt

end NLW

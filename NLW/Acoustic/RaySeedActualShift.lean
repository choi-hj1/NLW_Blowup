module

public import NLW.Acoustic.VanishCloseSlopeCharts
public import NLW.Radial.Asymptotic
import all NLW.Radial.Asymptotic
import NLW.Acoustic.SeedTaperParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The change from the outer chart to the hyperbolic chart

Proposition 6.1 measures derivatives in the hyperbolic metric for `κ ≥ K`, and in `κ` and the metric
of `S_J` for `κ ≤ K`. At the point with height `κ` and direction `u`, let `S = sinh ξ`, `T = cosh
ξ`. In the outer chart centered there, the position in the hyperbolic chart with the same center is
a function of the chart variables `(σ, v)` and of the parameters `1 / κ`, `S / J`, `T / J`, `1 / J`
and `u`. This file defines this function, proves the identity, and bounds its first and second
derivatives at the center uniformly for parameters in a compact set.

* `raySeedShift`: the function.
* `raySeedShift_eq_boost`: the identity.
* `exists_raySeedShift_bound`: the bounds.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Par" => ℝ × ℝ × ℝ × ℝ × Space

/-- The position in the hyperbolic chart of the point with chart variables `q = (σ, v)` in the outer
chart. The parameters are `p = (1 / κ, S / J, T / J, 1 / J, u)`. -/
@[expose] def raySeedShift (p : Par) (q : ℝ × Space) : Space :=
  let r := √(1 + p.1 * q.1)
  let u := p.2.2.2.2
  let ν := ‖u + p.2.2.2.1 • q.2‖⁻¹
  let τ := ν • (q.2 - ⟪q.2, u⟫_ℝ • u)
  let m := (r⁻¹ + r) / 2 * p.2.1 + (r⁻¹ - r) / 2 * p.2.2.1
  m • τ + ((r⁻¹ - r) / 2 - p.2.2.1 * m *
    (‖τ‖ ^ 2 / (1 + ν * (1 + p.2.2.2.1 * ⟪q.2, u⟫_ℝ)))) • u

theorem raySeedShift_zero (p : Par) : raySeedShift p 0 = 0 := by
  simp [raySeedShift]

/-- The outer chart read in the hyperbolic chart: near the center of the outer chart at the height
`κ > 0` and the direction `u`, `|u| = 1`, the boost to this center of the point with height `κ + σ`
and direction `u + v / J` is `raySeedShift`. -/
theorem raySeedShift_eq_boost {α L κ σ J : ℝ} (hα : 0 < α) (hL : 0 < L) (hκ : 0 < κ)
    (hσ : 0 < κ + σ) {u v : Space} (hu : ‖u‖ = 1) (hv : 0 < 1 + J⁻¹ * ⟪v, u⟫_ℝ) :
    let S := Real.sinh (radialXi α L κ)
    let T := Real.cosh (radialXi α L κ)
    joinedHyperboloidBoost (Real.sinh (radialXi α L (κ + σ)) • 
        (sphereNormalize (u + J⁻¹ • v) : Space)) (S • u) =
      raySeedShift (κ⁻¹, S / J, T / J, J⁻¹, u) (σ, v) := by
  intro S T
  have hr₀ : 0 < 1 + κ⁻¹ * σ := by
    have : 1 + κ⁻¹ * σ = (κ + σ) / κ := by field_simp
    rw [this]
    positivity
  set r := √(1 + κ⁻¹ * σ) with hr
  have hr₁ : 0 < r := Real.sqrt_pos.mpr hr₀
  set a := (r⁻¹ + r) / 2 with ha
  set b := (r⁻¹ - r) / 2 with hb
  have hξ : radialXi α L (κ + σ) = radialXi α L κ - Real.log r := by
    have hp : 0 < α * L * κ := by positivity
    have hp' : 0 < α * L * (κ + σ) := by positivity
    have e : α * L * (κ + σ) = α * L * κ * (1 + κ⁻¹ * σ) := by field_simp
    rw [radialXi, radialXi, hr, Real.log_sqrt hr₀.le, one_div, one_div, Real.log_inv, Real.log_inv,
      e, Real.log_mul hp.ne' hr₀.ne']
    ring
  have hS' : Real.sinh (radialXi α L (κ + σ)) = S * a + T * b := by
    rw [hξ, Real.sinh_sub, Real.cosh_log hr₁, Real.sinh_log hr₁]
    ring
  have hT' : Real.cosh (radialXi α L (κ + σ)) = T * a + S * b := by
    rw [hξ, Real.cosh_sub, Real.cosh_log hr₁, Real.sinh_log hr₁]
    ring
  have hTS : T ^ 2 = 1 + S ^ 2 := by
    have := Real.cosh_sq (radialXi α L κ)
    linarith only [this]
  have hT₀ : 0 < T := Real.cosh_pos _
  set S' := Real.sinh (radialXi α L (κ + σ))
  set T' := Real.cosh (radialXi α L (κ + σ)) with hT'def
  have hTS' : T' ^ 2 = 1 + S' ^ 2 := by
    have := Real.cosh_sq (radialXi α L (κ + σ))
    linarith only [this]
  -- The direction.
  set l := ⟪v, u⟫_ℝ with hl
  set w := u + J⁻¹ • v with hw
  have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hwu : ⟪w, u⟫_ℝ = 1 + J⁻¹ * l := by rw [hw, inner_add_left, real_inner_smul_left, huu]
  have hw₀ : w ≠ 0 := by
    intro h
    rw [h, inner_zero_left] at hwu
    linarith only [hwu, hv]
  have hn₀ : 0 < ‖w‖ := norm_pos_iff.mpr hw₀
  set ν := ‖w‖⁻¹ with hν
  have hν₀ : 0 < ν := inv_pos.mpr hn₀
  set τ := ν • (v - l • u) with hτ
  set c := ν * (1 + J⁻¹ * l) with hc
  have hc₀ : 0 < c := mul_pos hν₀ hv
  have hn : (sphereNormalize w : Space) = c • u + J⁻¹ • τ := by
    rw [coe_sphereNormalize_of_ne_zero hw₀, hτ, hc, hw]
    module
  have hτu : ⟪τ, u⟫_ℝ = 0 := by
    rw [hτ, real_inner_smul_left, inner_sub_left, real_inner_smul_left, huu, ← hl]
    ring
  have hone : c ^ 2 + J⁻¹ ^ 2 * ‖τ‖ ^ 2 = 1 := by
    have h₁ : ‖(sphereNormalize w : Space)‖ ^ 2 = 1 := by
      rw [mem_sphere_zero_iff_norm.mp (sphereNormalize w).2, one_pow]
    have h₂ := norm_add_sq_real (c • u) (J⁻¹ • τ)
    rw [← hn, h₁, real_inner_smul_left, real_inner_smul_right, real_inner_comm τ u, hτu, norm_smul,
      norm_smul, hu, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs] at h₂
    linarith only [h₂]
  have hun : ⟪(sphereNormalize w : Space), u⟫_ℝ = c := by
    rw [hn, inner_add_left, real_inner_smul_left, real_inner_smul_left, huu, hτu]
    ring
  -- The two time components.
  have ht₁ : joinedHyperboloidTime (S • u) = T := by
    rw [joinedHyperboloidTime, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs, ← hTS,
      Real.sqrt_sq hT₀.le]
  have ht₂ : joinedHyperboloidTime (S' • (sphereNormalize w : Space)) = T' := by
    rw [joinedHyperboloidTime, norm_smul, mem_sphere_zero_iff_norm.mp (sphereNormalize w).2,
      mul_one, Real.norm_eq_abs, sq_abs, ← hTS', Real.sqrt_sq (Real.cosh_pos _).le]
  have hS2 : S ^ 2 / (1 + T) = T - 1 := by
    rw [div_eq_iff (by linarith only [hT₀])]
    linear_combination -hTS
  have hkey : S' * c + (S' * (S * c) / (1 + T) - T') * S =
      b - T / J * (a * (S / J) + b * (T / J)) * (‖τ‖ ^ 2 / (1 + c)) := by
    have h₁ : S' * c + (S' * (S * c) / (1 + T) - T') * S =
        S' * c * (1 + S ^ 2 / (1 + T)) - S * T' := by ring
    have h₂ : a * (S / J) + b * (T / J) = S' * J⁻¹ := by
      rw [hS']
      ring
    have h₃ : J⁻¹ ^ 2 * ‖τ‖ ^ 2 / (1 + c) = 1 - c := by
      rw [div_eq_iff (by linarith only [hc₀])]
      linear_combination hone
    have h₄ : T / J * (S' * J⁻¹) * (‖τ‖ ^ 2 / (1 + c)) =
        T * S' * (J⁻¹ ^ 2 * ‖τ‖ ^ 2 / (1 + c)) := by ring
    rw [h₁, h₂, h₄, h₃, hS2, hS', hT']
    linear_combination b * hTS
  change joinedHyperboloidBoost (S' • (sphereNormalize w : Space)) (S • u) =
    (a * (S / J) + b * (T / J)) • τ +
      (b - T / J * (a * (S / J) + b * (T / J)) * (‖τ‖ ^ 2 / (1 + c))) • u
  rw [← hkey, joinedHyperboloidBoost, ht₁, ht₂, real_inner_smul_left, real_inner_smul_right, hun,
    hn, hS']
  module

/-- The compact set of the parameters: `1 / κ ≤ 2`, `S / J ≤ 4`, `T / J ≤ 4`, `1 / J ≤ 1` and
`|u| = 1`. -/
@[expose] def raySeedShiftParams : Set Par :=
  Icc (0 : ℝ) 2 ×ˢ (Icc (0 : ℝ) 4 ×ˢ (Icc (0 : ℝ) 4 ×ˢ (Icc (0 : ℝ) 1 ×ˢ sphere (0 : Space) 1)))

/-- The function is smooth in the parameters and in the chart variables at the center. -/
private theorem contDiffAt_raySeedShift_joint {p : Par} (hp : p ∈ raySeedShiftParams) :
    ContDiffAt ℝ ∞ (fun x : Par × (ℝ × Space) ↦ raySeedShift x.1 x.2) (p, 0) := by
  have hu : ‖p.2.2.2.2‖ = 1 := mem_sphere_zero_iff_norm.mp hp.2.2.2.2
  have hu₀ : p.2.2.2.2 ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hr : ContDiffAt ℝ ∞ (fun x : Par × (ℝ × Space) ↦ √(1 + x.1.1 * x.2.1)) (p, 0) :=
    (contDiffAt_const.add (contDiffAt_fst.fst.mul contDiffAt_snd.fst)).sqrt (by simp)
  have hri : ContDiffAt ℝ ∞ (fun x : Par × (ℝ × Space) ↦ (√(1 + x.1.1 * x.2.1))⁻¹) (p, 0) :=
    hr.inv (by simp)
  have hU : ContDiffAt ℝ ∞ (fun x : Par × (ℝ × Space) ↦ x.1.2.2.2.2) (p, 0) :=
    contDiffAt_fst.snd.snd.snd.snd
  have hj : ContDiffAt ℝ ∞ (fun x : Par × (ℝ × Space) ↦ x.1.2.2.2.1) (p, 0) :=
    contDiffAt_fst.snd.snd.snd.fst
  have hV : ContDiffAt ℝ ∞ (fun x : Par × (ℝ × Space) ↦ x.2.2) (p, 0) := contDiffAt_snd.snd
  have hl := hV.inner ℝ hU
  have hw₀ : p.2.2.2.2 + p.2.2.2.1 • (0 : ℝ × Space).2 ≠ 0 := by
    rwa [Prod.snd_zero, smul_zero, add_zero]
  have hν : ContDiffAt ℝ ∞ (fun x : Par × (ℝ × Space) ↦ ‖x.1.2.2.2.2 + x.1.2.2.2.1 • x.2.2‖⁻¹)
      (p, 0) :=
    ((hU.add (hj.smul hV)).norm ℝ hw₀).inv (norm_ne_zero_iff.mpr hw₀)
  have hτ := hν.smul (hV.sub (hl.smul hU))
  have hs : ContDiffAt ℝ ∞ (fun x : Par × (ℝ × Space) ↦ x.1.2.1) (p, 0) := contDiffAt_fst.snd.fst
  have ht : ContDiffAt ℝ ∞ (fun x : Par × (ℝ × Space) ↦ x.1.2.2.1) (p, 0) :=
    contDiffAt_fst.snd.snd.fst
  have hm := (((hri.add hr).div_const 2).mul hs).add (((hri.sub hr).div_const 2).mul ht)
  refine (hm.smul hτ).add ((((hri.sub hr).div_const 2).sub
    ((ht.mul hm).mul ((hτ.norm_sq ℝ).div (contDiffAt_const.add
        (hν.mul (contDiffAt_const.add (hj.mul hl)))) ?_))).smul hU)
  simp [hu]

/-- The first two derivatives at the center are bounded uniformly in the parameters. -/
theorem exists_raySeedShift_bound : ∃ C ≥ (1 : ℝ), ∀ p ∈ raySeedShiftParams,
    ContDiffAt ℝ ∞ (raySeedShift p) 0 ∧
      ∀ i, 1 ≤ i → i ≤ 2 → ‖iteratedFDeriv ℝ i (raySeedShift p) 0‖ ≤ C := by
  let F : Par × (ℝ × Space) → Space := fun x ↦ raySeedShift x.1 x.2
  have hK : IsCompact raySeedShiftParams := isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_sphere _ _))))
  have hb (i : ℕ) : ∃ A : ℝ, ∀ p ∈ raySeedShiftParams, ‖iteratedFDeriv ℝ i F (p, 0)‖ ≤ A := by
    refine hK.exists_bound_of_continuousOn fun p hp ↦ ContinuousAt.continuousWithinAt ?_
    have h₁ : ContinuousAt (iteratedFDeriv ℝ i F) (p, 0) :=
      ((contDiffAt_raySeedShift_joint hp).iteratedFDeriv_right (m := 0) (by simp)).continuousAt
    exact ContinuousAt.comp (f := fun p : Par ↦ (p, (0 : ℝ × Space))) h₁
      (continuous_id.prodMk continuous_const).continuousAt
  choose A hA using hb
  refine ⟨1 + |A 1| + |A 2|, by linarith only [abs_nonneg (A 1), abs_nonneg (A 2)],
    fun p hp ↦ ?_⟩
  let ι : ℝ × Space →L[ℝ] Par × (ℝ × Space) := ContinuousLinearMap.inr ℝ Par (ℝ × Space)
  have he : raySeedShift p = fun q ↦ F (ι q + (p, 0)) := by
    funext q
    have h₁ : ι q + (p, (0 : ℝ × Space)) = (p, q) := by
      change ((0 : Par), q) + (p, 0) = _
      rw [Prod.mk_add_mk, zero_add, add_zero]
    rw [h₁]
  have h₀ : ι 0 + (p, (0 : ℝ × Space)) = (p, 0) := by rw [map_zero, zero_add]
  have hF : ContDiffAt ℝ ∞ F (ι 0 + (p, 0)) := by
    rw [h₀]
    exact contDiffAt_raySeedShift_joint hp
  rw [he]
  refine ⟨ContDiffAt.comp (f := fun q : ℝ × Space ↦ ι q + (p, 0)) 0 hF
    (ι.contDiff.add contDiff_const).contDiffAt, fun i h₁ h₂ ↦ ?_⟩
  have hn := seedTaper_norm_iteratedFDeriv_comp_affine_le ι
    (ContinuousLinearMap.norm_inr_le_one ℝ Par (ℝ × Space)) (p, (0 : ℝ × Space)) hF i
  refine hn.trans ?_
  rw [h₀]
  refine (hA i _ hp).trans ((le_abs_self _).trans ?_)
  interval_cases i
  · linarith only [abs_nonneg (A 2)]
  · linarith only [abs_nonneg (A 1)]

end NLW

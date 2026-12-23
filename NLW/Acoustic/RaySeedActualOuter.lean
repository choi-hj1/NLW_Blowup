module

public import NLW.Acoustic.RaySeedActualShift
public import NLW.Acoustic.BaseFamilySeedInputsField

import NLW.Acoustic.SeedTaperParts
import all NLW.Acoustic.OuterPhaseCollar
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # From the ball charts to the outer charts

Proposition 6.1: a bound of the derivatives of order at most two in the regular hyperbolic charts
gives the same bound in the time angles, `κ` and the round metric of `S_J`, with a numerical
constant, for `κ ≥ 1 / 2`. Here `J` is the radius `sinh ξ₀` of the null sphere.

* `exists_raySeed_outer_jets`: the bound.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff InnerProductSpace Topology Nat

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Seed" => Angles × ℝ × Space

/-- The radius and the time at the height `κ ≥ 1 / 2` against the radius `J` of the null sphere, for
`α L ≤ 1 / 8` and `α L κ < 1`. -/
private theorem raySeed_ratio_bounds {α L κ : ℝ} (hα : 0 < α) (hL : 0 < L) (hαL : α * L ≤ 1 / 8)
    (hκ : 1 / 2 ≤ κ) (hκ₁ : α * L * κ < 1) :
    let J := nullSphereRadius (α * L)
    1 ≤ J ∧ Real.sinh (radialXi α L κ) / J ∈ Icc (0 : ℝ) 4 ∧
      Real.cosh (radialXi α L κ) / J ∈ Icc (0 : ℝ) 4 := by
  intro J
  have hκ₀ : 0 < κ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hκ
  have hp : 0 < α * L := mul_pos hα hL
  set r := √(α * L) with hr
  set k := √κ with hk
  have hr₀ : 0 < r := Real.sqrt_pos.mpr hp
  have hk₀ : 0 < k := Real.sqrt_pos.mpr hκ₀
  have hr2 : r ^ 2 = α * L := Real.sq_sqrt hp.le
  have hk2 : k ^ 2 = κ := Real.sq_sqrt hκ₀.le
  have hr₁ : r ≤ 3 / 8 := Real.sqrt_le_iff.mpr ⟨by norm_num, hαL.trans (by norm_num)⟩
  have hk₁ : 2 / 3 ≤ k := Real.le_sqrt_of_sq_le (by linarith only [hκ])
  have hJ : J = (1 - α * L) / (2 * r) := rfl
  have hJ₁ : 7 / 16 ≤ J * r := by
    rw [hJ, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hαL hr₀.le
    linarith only [this]
  have hJ₀ : 0 < J := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h hr₀.le
    linarith only [hJ₁, this]
  have hS : Real.sinh (radialXi α L κ) = (1 - α * L * κ) / (2 * (r * k)) := by
    rw [sinh_radialXi_eq hα hL hκ₀, Real.sqrt_mul hp.le]
  have hS₀ : 0 ≤ Real.sinh (radialXi α L κ) := by
    rw [hS]
    exact div_nonneg (by linarith only [hκ₁]) (by positivity)
  have hT₀ := Real.cosh_pos (radialXi α L κ)
  have hexp : Real.exp (radialXi α L κ) * (r * k) = 1 := by
    have h₁ := Real.exp_pos (radialXi α L κ)
    have h₂ : Real.exp (radialXi α L κ) ^ 2 * (α * L * κ) = 1 := by
      have h₃ := radialKappa_radialXi hα hL hκ₀
      rw [radialKappa, div_eq_iff hp.ne'] at h₃
      rw [mul_comm (α * L) κ, ← h₃, pow_two, ← Real.exp_add, ← Real.exp_add,
        show radialXi α L κ + radialXi α L κ + -2 * radialXi α L κ = 0 by ring, Real.exp_zero]
    refine (pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).mp ?_
    rw [mul_pow, mul_pow, hr2, hk2]
    exact h₂
  have hT₁ : Real.cosh (radialXi α L κ) ≤ Real.exp (radialXi α L κ) := by
    have h := Real.cosh_add_sinh (radialXi α L κ)
    linarith only [h, hS₀]
  have hT : Real.cosh (radialXi α L κ) ≤ 4 * J := by
    refine hT₁.trans ?_
    have h₁ : Real.exp (radialXi α L κ) = (r * k)⁻¹ := eq_inv_of_mul_eq_one_left hexp
    rw [h₁, inv_le_iff_one_le_mul₀ (by positivity)]
    have h₂ := mul_le_mul hJ₁ hk₁ (by norm_num) (by positivity)
    linarith only [h₂]
  refine ⟨?_, ⟨by positivity, (div_le_iff₀ hJ₀).mpr ?_⟩, ⟨by positivity, (div_le_iff₀ hJ₀).mpr hT⟩⟩
  · have h₂ := mul_le_mul_of_nonneg_left hr₁ hJ₀.le
    linarith only [h₂, hJ₁]
  · exact (Real.sinh_lt_cosh _).le.trans hT

/-- **From the ball charts to the outer charts.** There is a numerical constant `C ≥ 1` with the
following property. Let `α L ≤ 1 / 8`, `κ ≥ 1 / 2` and `α L κ < 1`, let
`J = nullSphereRadius (α L)`, and let the function `h` of the time angles, the height and the
direction be read from the field `f` on the ball, that is `h (θ', κ', n) = f (θ', sinh ξ(κ') n)` for
all heights `κ'` near `κ`. If `f` is twice continuously differentiable in the hyperbolic chart
centered at `(θ, sinh ξ(κ) u)`, with derivatives of order at most two bounded by `σ` at the center,
then `h` is twice continuously differentiable in the outer chart of `S_J` centered at `(θ, κ, u)`,
with derivatives of order at most two bounded by `C σ`. -/
theorem exists_raySeed_outer_jets : ∃ C ≥ (1 : ℝ), ∀ {α L κ σ : ℝ} {f : Slow → ℝ} {h : Seed → ℝ}
    {θ : Angles} {u : UnitSphere}, 0 < α → 0 < L → α * L ≤ 1 / 8 → 1 / 2 ≤ κ → α * L * κ < 1 →
    let x := Real.sinh (radialXi α L κ) • (u : Space)
    let J := nullSphereRadius (α * L)
    (∀ᶠ κ' in 𝓝 κ, ∀ (θ' : Angles) (n : UnitSphere),
      h (θ', κ', (n : Space)) = f (θ', Real.sinh (radialXi α L κ') • (n : Space))) →
    ContDiffAt ℝ 2 (seedBallChart f θ x) 0 →
    (∀ i ≤ 2, ‖iteratedFDeriv ℝ i (seedBallChart f θ x) 0‖ ≤ σ) →
    ContDiffAt ℝ 2 (seedOuterChart J h θ κ u) 0 ∧
      ∀ i ≤ 2, ‖iteratedFDeriv ℝ i (seedOuterChart J h θ κ u) 0‖ ≤ C * σ := by
  obtain ⟨C, hC, hshift⟩ := exists_raySeedShift_bound
  refine ⟨2 * C ^ 2, by
    have := one_le_pow₀ hC (n := 2)
    linarith only [this], ?_⟩
  intro α L κ σ f h θ u hα hL hαL hκ hκ₁ x J hread hf hσ
  have hκ₀ : 0 < κ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hκ
  have hσ₀ : 0 ≤ σ := (norm_nonneg _).trans (hσ 0 (Nat.zero_le _))
  have hu : ‖(u : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  obtain ⟨hJ₁, hS, hT⟩ := raySeed_ratio_bounds hα hL hαL hκ hκ₁
  have hJ : 0 < J := one_pos.trans_le hJ₁
  let p : ℝ × ℝ × ℝ × ℝ × Space := (κ⁻¹, Real.sinh (radialXi α L κ) / J,
    Real.cosh (radialXi α L κ) / J, J⁻¹, (u : Space))
  have hp : p ∈ raySeedShiftParams := by
    refine ⟨⟨by positivity, ?_⟩, hS, hT, ⟨by positivity, inv_le_one_of_one_le₀ hJ₁⟩, u.2⟩
    rw [inv_le_comm₀ hκ₀ two_pos]
    linarith only [hκ]
  obtain ⟨hs, hsb⟩ := hshift p hp
  let Ψ : Seed → Slow := fun w ↦ (w.1, raySeedShift p w.2)
  have hΨ : ContDiffAt ℝ ∞ Ψ 0 :=
    contDiffAt_fst.prodMk (ContDiffAt.comp (g := raySeedShift p) (f := fun w : Seed ↦ w.2)
      (0 : Seed) hs contDiffAt_snd)
  have hΨ0 : Ψ 0 = 0 := by
    change ((0 : Angles), raySeedShift p 0) = 0
    rw [raySeedShift_zero]
    rfl
  -- The two charts agree near the center.
  have hchart : seedOuterChart J h θ κ u =ᶠ[𝓝 0] seedBallChart f θ x ∘ Ψ := by
    have hc₁ : ContinuousAt (fun w : Seed ↦ κ + w.2.1) 0 := by fun_prop
    have hc₂ : ContinuousAt (fun w : Seed ↦ 1 + J⁻¹ * ⟪w.2.2, (u : Space)⟫_ℝ) 0 := by fun_prop
    have h₁ : ∀ᶠ κ' in 𝓝 (κ + (0 : Seed).2.1), ∀ (θ' : Angles) (n : UnitSphere),
        h (θ', κ', (n : Space)) = f (θ', Real.sinh (radialXi α L κ') • (n : Space)) := by
      rwa [Prod.snd_zero, Prod.fst_zero, add_zero]
    have h₂ : (0 : ℝ) < κ + (0 : Seed).2.1 := by
      rwa [Prod.snd_zero, Prod.fst_zero, add_zero]
    have h₃ : (0 : ℝ) < 1 + J⁻¹ * ⟪(0 : Seed).2.2, (u : Space)⟫_ℝ := by simp
    filter_upwards [hc₁.eventually h₁, hc₁.eventually (lt_mem_nhds h₂),
      hc₂.eventually (lt_mem_nhds h₃)] with w hw₁ hw₂ hw₃
    change h (θ + w.1, κ + w.2.1, (sphereNormalize ((u : Space) + J⁻¹ • w.2.2) : Space)) =
      f (θ + w.1, joinedHyperboloidBoost (raySeedShift p w.2) (-x))
    rw [hw₁, ← raySeedShift_eq_boost hα hL hκ₀ hw₂ hu hw₃, joinedHyperboloidBoost_neg_inverse]
  -- The derivatives of the change of charts.
  have hΨb (i : ℕ) (h₁ : 1 ≤ i) (h₂ : i ≤ 2) : ‖iteratedFDeriv ℝ i Ψ 0‖ ≤ C ^ i := by
    have hi : (i : ℕ∞ω) ≤ ∞ := by simp
    have hfst : ‖iteratedFDeriv ℝ i (fun w : Seed ↦ w.1) 0‖ ≤ 1 := by
      have hd : fderiv ℝ (fun w : Seed ↦ w.1) =
          fun _ ↦ ContinuousLinearMap.fst ℝ Angles (ℝ × Space) := funext fun w ↦ fderiv_fst
      interval_cases i
      · rw [norm_iteratedFDeriv_one, hd]
        exact ContinuousLinearMap.norm_fst_le ..
      · rw [← norm_iteratedFDeriv_fderiv, hd, iteratedFDeriv_const_of_ne one_ne_zero]
        simp
    have hsnd : ‖iteratedFDeriv ℝ i (fun w : Seed ↦ raySeedShift p w.2) 0‖ ≤ C := by
      have h₃ := seedTaper_norm_iteratedFDeriv_comp_affine_le
        (ContinuousLinearMap.snd ℝ Angles (ℝ × Space)) (ContinuousLinearMap.norm_snd_le ..) 0
          (f := raySeedShift p) (x := 0) (by simpa using hs) i
      simp only [add_zero, map_zero] at h₃
      exact h₃.trans (hsb i h₁ h₂)
    have h₃ : iteratedFDeriv ℝ i Ψ 0 = (iteratedFDeriv ℝ i (fun w : Seed ↦ w.1) 0).prod
        (iteratedFDeriv ℝ i (fun w : Seed ↦ raySeedShift p w.2) 0) :=
      iteratedFDeriv_prodMk (contDiffAt_fst.of_le hi)
        ((ContDiffAt.comp (g := raySeedShift p) (f := fun w : Seed ↦ w.2) (0 : Seed) hs
          contDiffAt_snd).of_le hi) le_rfl
    rw [h₃, ContinuousMultilinearMap.opNorm_prod]
    exact (max_le (hfst.trans hC) hsnd).trans (le_self_pow₀ hC (Nat.one_le_iff_ne_zero.mp h₁))
  have hΨ2 : ContDiffAt ℝ 2 Ψ 0 := hΨ.of_le (by simp)
  have hfΨ : ContDiffAt ℝ 2 (seedBallChart f θ x) (Ψ 0) := by rwa [hΨ0]
  refine ⟨(hfΨ.comp 0 hΨ2).congr_of_eventuallyEq hchart, fun i hi ↦ ?_⟩
  rw [(hchart.iteratedFDeriv (𝕜 := ℝ) i).eq_of_nhds]
  have hle : (i : ℕ∞ω) ≤ 2 := by exact_mod_cast hi
  refine (comp_bound (hfΨ.of_le hle) (hΨ2.of_le hle)
    (fun j hj ↦ by rw [hΨ0]; exact hσ j (hj.trans hi))
    (fun j h₁ hj ↦ hΨb j h₁ (hj.trans hi))).trans ?_
  have hfac : (i ! : ℝ) ≤ 2 := by exact_mod_cast Nat.factorial_le hi
  have hpow : C ^ i ≤ C ^ 2 := pow_le_pow_right₀ hC hi
  calc (i ! : ℝ) * σ * C ^ i ≤ 2 * σ * C ^ 2 := by gcongr
    _ = 2 * C ^ 2 * σ := by ring

end NLW

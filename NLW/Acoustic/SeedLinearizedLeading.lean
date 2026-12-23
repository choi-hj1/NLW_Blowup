module

public import NLW.Acoustic.SeedLinearizedRadialOperator
import NLW.Acoustic.SeedTrialOpFarSmall
import NLW.Radial.DirectionalLinearOuterFamily
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The leading part of the outer prescription

Lemma 6.2. For `α = 0` the coefficients of the outer prescription, the construction (6.1) for the
scaled equation (3.5), depend on the base only through `R^app`, in the coefficient of `(ε ∂_κ)²`,
which is `κ - 1 / R^app`, and in the coefficient of `ε ∂_κ`, which is the derivative of `-1 /
R^app`. Hence the operator of a trial field minus the operator of the radial background is `∂_x (P₁
∂_x)` with `P₁ = χ (1 / R_b - 1 / R^app)` plus the small operator `seedTrialOpFarE`.
-/

public section

open Filter Finset Set
open scoped BigOperators ContDiff Topology

namespace NLW

open ScaledAcousticJet

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Frame" => Option (Option (Fin 3))

section Zero

variable (L κ : ℝ) (u u' : Frame → ℝ) (H H' : Frame → Frame → ℝ)

/-- The coefficients of second order for `α = 0`. -/
theorem seedLinearized_C₂_zero (k n : Frame) : seedTrialOpC₂ 0 L κ u k n =
    (if k = none ∧ n = none then 2 * κ - (u none)⁻¹ else 0) +
      (seedTrialOpC₂ 0 L κ 0 k n - if k = none ∧ n = none then 2 * κ else 0) := by
  have h (u : Frame → ℝ) (K : Frame → Frame → ℝ) :
      seedTrialOpPrincipal 0 L κ (seedTrialOpInvOf u 0) (seedTrialOpArgOf u 0 0 K) =
        (2 * κ - (u none)⁻¹) * K none none + 2 * K (some none) none +
          1 / 2 * angularCoeff 0 L κ * ∑ i, K (some (some i)) (some (some i)) := by
    have hi : (2 * (2 * u none))⁻¹ = 1 / 4 * (u none)⁻¹ := by
      rw [← mul_assoc, mul_inv]
      norm_num
    simp only [seedTrialOpPrincipal, SeedTrialOpInv.numerator, SeedTrialOpInv.slope, seedTrialOpInvOf,
      seedTrialOpArgOf, zero_mul, mul_zero, sub_zero, add_zero, one_mul, mul_one, inv_one, hi]
    ring
  have hU (k n : Frame) : seedTrialOpUnit k n none none = if k = none ∧ n = none then 1 else 0 := by
    rw [seedTrialOpUnit]
    by_cases hk : k = none
    · subst hk
      by_cases hn : n = none
      · subst hn
        simp
      · simp [hn, Ne.symm hn]
    · simp [hk, Ne.symm hk]
  have hsymm : (n = none ∧ k = none) ↔ (k = none ∧ n = none) := and_comm
  rw [seedTrialOpC₂, seedTrialOpC₂, h, h, h, h, hU, hU]
  simp only [hsymm, Pi.zero_apply, inv_zero, sub_zero]
  split_ifs <;> ring

/-- The coefficients of first order at one base for `α = 0`. -/
theorem seedLinearized_C₁_zero (k : Frame) : seedTrialOpC₁ 0 L κ u 0 H k =
    if k = none then H none none * (u none)⁻¹ ^ 2 else 0 := by
  have h (q : Frame → ℝ) : seedTrialOpVariation 0 L κ (seedTrialOpInvOf u H)
      (seedTrialOpArgOf u H q 0) = H none none * (u none)⁻¹ ^ 2 * q none := by
    have hi : (2 * (2 * u none))⁻¹ = 1 / 4 * (u none)⁻¹ := by
      rw [← mul_assoc, mul_inv]
      norm_num
    simp only [seedTrialOpVariation, seedTrialOpVarN, seedTrialOpVarK, seedTrialOpVarA,
      SeedTrialOpInv.radial, SeedTrialOpInv.time, SeedTrialOpInv.numerator, SeedTrialOpInv.slope,
      seedTrialOpInvOf, seedTrialOpArgOf, zero_mul, mul_zero, sub_zero, add_zero, one_mul,
      mul_one, inv_one, neg_zero, hi]
    ring
  have h₁ : seedTrialOpC₁ 0 L κ u 0 H k = seedTrialOpVariation 0 L κ (seedTrialOpInvOf u H)
      (seedTrialOpArgOf u H (Pi.single k 1) 0) := by
    simp only [seedTrialOpC₁, smul_zero, add_zero, intervalIntegral.integral_const, sub_zero, one_smul]
  rw [h₁, h]
  by_cases hk : k = none
  · subst hk
    simp
  · simp [hk, Ne.symm hk]

end Zero

section Gap

variable (q : JoinedParams) (A : Smooth)

private theorem trialAt_zero (z : Outer) : seedTrialOpTrialAt q 0 z = 0 := by
  funext n
  rw [seedTrialOpTrialAt, seedTrialOpShellTrial_zero]
  rfl

/-- The difference `1 / R_b - 1 / R^app`. -/
theorem seedLinearized_gap_eq (z : Outer) : seedTrialOpFarGap q A z =
    1 / 2 * ((seedTrialOpFirstAt q 0 z none)⁻¹ - (seedTrialOpFirstAt q A z none)⁻¹) := by
  rw [seedTrialOpFarGap, seedTrialOpFarC₂, seedTrialOpFarC₂, trialAt_zero, add_zero, add_zero,
    seedLinearized_C₂_zero, seedLinearized_C₂_zero _ _ (seedTrialOpFirstAt q 0 z)]
  simp only [and_self, ite_true]
  ring

/-- Its derivative. -/
theorem seedLinearized_gapRate_eq (z : Outer) : seedTrialOpFarGapRate q A z =
    q.ε / 2 * (seedTrialOpSecondAt q A z none none * (seedTrialOpFirstAt q A z none)⁻¹ ^ 2 -
      seedTrialOpSecondAt q 0 z none none * (seedTrialOpFirstAt q 0 z none)⁻¹ ^ 2) := by
  rw [seedTrialOpFarGapRate, seedTrialOpFarC₁, seedTrialOpFarC₁, trialAt_zero, seedLinearized_C₁_zero,
    seedLinearized_C₁_zero, ite_eq_left rfl, ite_eq_left rfl]

/-- The coefficients for `α = 0` of the base minus those of the radial background. -/
theorem seedLinearized_far_zero (z : Outer) :
    (∀ k n, 1 / 2 * (seedTrialOpFarC₂ q 0 A 0 k n z - seedTrialOpFarC₂ q 0 0 0 k n z) =
      if k = none ∧ n = none then seedTrialOpFarGap q A z else 0) ∧
    ∀ k, q.ε / 2 * (seedTrialOpFarC₁ q 0 A 0 k z - seedTrialOpFarC₁ q 0 0 0 k z) =
      if k = none then seedTrialOpFarGapRate q A z else 0 := by
  refine ⟨fun k n => ?_, fun k => ?_⟩
  · split_ifs with h
    · rw [h.1, h.2]
      rfl
    · rw [seedTrialOpFarC₂, seedTrialOpFarC₂, seedLinearized_C₂_zero,
        seedLinearized_C₂_zero _ _ (seedTrialOpFirstAt q 0 z + _)]
      simp only [h, ite_false, sub_self, mul_zero]
  · split_ifs with h
    · rw [h]
      rfl
    · rw [seedTrialOpFarC₁, seedTrialOpFarC₁, trialAt_zero, seedLinearized_C₁_zero,
        seedLinearized_C₁_zero, ite_eq_right h, ite_eq_right h, sub_self, mul_zero]

end Gap

section Apply

variable {q : JoinedParams} {A : Smooth} {z : Outer}

/-- The conditions at a point of the unit sphere: the cutoff is one near the point, or the correction
vanishes near the point. The first derivatives along `∂_κ` do not vanish. -/
structure SeedLinearizedLeadingAt (q : JoinedParams) (A : Smooth) (z : Outer) : Prop where
  norm : ‖z.2.2‖ = 1
  cutoff : seedTrialOpFarWeight q =ᶠ[𝓝 z.1] 1 ∨ (A : Outer → ℝ) =ᶠ[𝓝 z] 0
  base : seedTrialOpFirstAt q A z none ≠ 0
  radial : seedTrialOpFirstAt q 0 z none ≠ 0

/-- The value of a derivative along a line on which the direction is fixed. -/
private theorem hasDerivAt_line (W : Smooth) (z : Outer) (v : ℝ × (ℝ × ℝ)) :
    HasDerivAt (fun t : ℝ => (W : Outer → ℝ) (z + t • (v.1, v.2, (0 : Space))))
      (fderiv ℝ (W : Outer → ℝ) z (v.1, v.2, 0)) 0 := by
  have h₁ : HasDerivAt (fun t : ℝ => z + t • ((v.1, v.2, 0) : Outer)) (v.1, v.2, 0) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const ((v.1, v.2, 0) : Outer)).const_add z
  exact (((joinedSmoothAlgebra_contDiff W).differentiable (by simp) z).hasFDerivAt).comp_hasDerivAt_of_eq
    (0 : ℝ) h₁ (by rw [zero_smul, add_zero])

variable (h : SeedLinearizedLeadingAt q A z)
  (hW : SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q) (seedTrialOpFarGap q A))
  (hR : SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q)
    (seedTrialOpFarGapRate q A))

include h hW

/-- The derivative of `P₁` along a line on which the direction is fixed. -/
private theorem fderiv_wave (v : ℝ × (ℝ × ℝ)) :
    fderiv ℝ (seedTrialOpWave q A : Outer → ℝ) z (v.1, v.2, 0) = seedTrialOpFarWeight q z.1 *
      (1 / 2 * (fderiv ℝ (seedTrialOpShellFirst q A none : Outer → ℝ) z (v.1, v.2, 0) *
          (seedTrialOpFirstAt q A z none)⁻¹ ^ 2 -
        fderiv ℝ (seedTrialOpShellFirst q 0 none : Outer → ℝ) z (v.1, v.2, 0) *
          (seedTrialOpFirstAt q 0 z none)⁻¹ ^ 2)) := by
  let l : ℝ → Outer := fun t => z + t • (v.1, v.2, (0 : Space))
  have hl : ContinuousAt l 0 := by fun_prop
  have hl₀ : l 0 = z := by simp [l]
  have hly (t : ℝ) : ‖(l t).2.2‖ = 1 := by
    change ‖z.2.2 + t • (0 : Space)‖ = 1
    rw [smul_zero, add_zero, h.norm]
  have hval (t : ℝ) : (seedTrialOpWave q A : Outer → ℝ) (l t) =
      seedTrialOpFarWeight q (l t).1 * seedTrialOpFarGap q A (l t) := hW.apply (hly t)
  have hd (B : Smooth) (hB : seedTrialOpFirstAt q B z none ≠ 0) :
      HasDerivAt (fun t => (seedTrialOpFirstAt q B (l t) none)⁻¹)
        (-fderiv ℝ (seedTrialOpShellFirst q B none : Outer → ℝ) z (v.1, v.2, 0) *
          (seedTrialOpFirstAt q B z none)⁻¹ ^ 2) 0 := by
    have h₁ := (hasDerivAt_line (seedTrialOpShellFirst q B none) z v).fun_inv (by
      rw [zero_smul, add_zero]
      exact hB)
    refine h₁.congr_deriv ?_
    rw [zero_smul, add_zero, div_eq_mul_inv, inv_pow]
    rfl
  have hw := hasDerivAt_line (seedTrialOpWave q A) z v
  rcases h.cutoff with hc | hc
  · have h₂ := ((hd 0 h.radial).sub (hd A h.base)).const_mul (1 / 2)
    have h₃ := hw.unique (h₂.congr_of_eventuallyEq (by
      have h₄ : ∀ᶠ t in 𝓝 (0 : ℝ), seedTrialOpFarWeight q (l t).1 = 1 :=
        (continuous_fst.continuousAt.comp hl).eventually (by
          change ∀ᶠ x in 𝓝 (l 0).1, _
          rw [hl₀]
          exact hc)
      filter_upwards [h₄] with t ht
      exact (hval t).trans (by rw [ht, one_mul, seedLinearized_gap_eq]; rfl)))
    rw [h₃, hc.self_of_nhds, Pi.one_apply]
    ring
  · -- both sides vanish
    have h₀ : (A : Outer → ℝ) =ᶠ[𝓝 z] ((0 : Smooth) : Outer → ℝ) := hc
    have h₁ : (seedTrialOpShellFirst q A none : Outer → ℝ) =ᶠ[𝓝 z] seedTrialOpShellFirst q 0 none := by
      filter_upwards [h₀.eventuallyEq_nhds] with w hw
      have h₂ (n : Frame) : (q.outerField n A : Outer → ℝ) w =
          (q.outerField n (0 : Smooth) : Outer → ℝ) w := by
        match n with
        | none =>
          rw [q.outerField_radial_apply, q.outerField_radial_apply, hw.fderiv_eq]
        | some none =>
          rw [q.outerField_time_eq_fderiv, q.outerField_time_eq_fderiv, hw.fderiv_eq]
        | some (some i) =>
          rw [q.outerField_rotation_apply, q.outerField_rotation_apply, hw.fderiv_eq]
      change _ + q.ε⁻¹ * ((q.outerField none A : Outer → ℝ) w -
        (seedTrialOpTurnField q : Outer → ℝ) w * (q.outerField (some none) A : Outer → ℝ) w) =
          _ + q.ε⁻¹ * ((q.outerField none (0 : Smooth) : Outer → ℝ) w -
            (seedTrialOpTurnField q : Outer → ℝ) w * (q.outerField (some none) (0 : Smooth) :
              Outer → ℝ) w)
      rw [h₂, h₂]
    have h₃ : (fun t => (seedTrialOpWave q A : Outer → ℝ) (l t)) =ᶠ[𝓝 0] fun _ => 0 := by
      have h₄ : ∀ᶠ t in 𝓝 (0 : ℝ), (seedTrialOpShellFirst q A none : Outer → ℝ) (l t) =
          (seedTrialOpShellFirst q 0 none : Outer → ℝ) (l t) := hl.eventually (by rw [hl₀]; exact h₁)
      filter_upwards [h₄] with t ht
      rw [hval, seedLinearized_gap_eq, seedTrialOpFirstAt, seedTrialOpFirstAt, ht, sub_self, mul_zero,
        mul_zero]
    have h₅ := hw.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h₃)
    rw [h₅, h₁.fderiv_eq, seedTrialOpFirstAt, seedTrialOpFirstAt, h₁.self_of_nhds, sub_self, mul_zero,
      mul_zero]

include hR

/-- Lemma 6.2: the derivative of `P₁` is the cutoff times the derivative of `1 / R_b - 1 / R^app`;
no derivative of the cutoff occurs, because the difference vanishes near the points at which the
cutoff is not constant. -/
theorem seedLinearized_wave_rate : (q.outerField none (seedTrialOpWave q A) : Outer → ℝ) z =
    (seedTrialOpWaveRate q A : Outer → ℝ) z + (seedTrialOpTurnField q : Outer → ℝ) z *
      (q.outerField (some none) (seedTrialOpWave q A) : Outer → ℝ) z := by
  have e₁ := fderiv_wave h hW (1, 0)
  have e₂ := fderiv_wave h hW (0, q.Ω)
  have hsec (B : Smooth) : q.ε * seedTrialOpSecondAt q B z none none =
      fderiv ℝ (seedTrialOpShellFirst q B none : Outer → ℝ) z (1, 0, 0) -
        (seedTrialOpTurnField q : Outer → ℝ) z *
          fderiv ℝ (seedTrialOpShellFirst q B none : Outer → ℝ) z (0, q.Ω, 0) := by
    rw [← q.outerField_radial_apply, ← q.outerField_time_eq_fderiv]
    change q.ε * (q.ε⁻¹ * _) = _
    rw [mul_inv_cancel_left₀ q.eps_pos.ne']
    rfl
  have hrate : (seedTrialOpWaveRate q A : Outer → ℝ) z =
      seedTrialOpFarWeight q z.1 * seedTrialOpFarGapRate q A z := hR.apply h.norm
  rw [q.outerField_radial_apply, q.outerField_time_eq_fderiv, hrate, seedLinearized_gapRate_eq]
  refine e₁.trans ?_
  rw [show fderiv ℝ (seedTrialOpWave q A : Outer → ℝ) z (0, q.Ω, 0) = _ from e₂]
  linear_combination seedTrialOpFarWeight q z.1 * (-(1 / 2)) *
    ((seedTrialOpFirstAt q A z none)⁻¹ ^ 2 * hsec A - (seedTrialOpFirstAt q 0 z none)⁻¹ ^ 2 * hsec 0)

/-- Lemma 6.2: the small operator of the outer prescription is, at a point of the unit sphere, the
cutoff times the operator of the trial field minus the one of the radial background, minus `∂_x (P₁
∂_x F)`. -/
theorem smallOuter_seedTrialOpFarE_eq {V : Smooth}
    (h₂ : ∀ k n, SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q)
      (seedTrialOpFarD₂ q A V k n))
    (h₁ : ∀ k, SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q)
      (seedTrialOpFarD₁ q A V k)) (F : Smooth) :
    (q.smallOuter (seedTrialOpFarE q A V) F : Outer → ℝ) z = seedTrialOpFarWeight q z.1 *
        (seedLinearizedFar q A V F z - seedLinearizedFar q 0 0 F z) -
      (q.outerField none (seedTrialOpWave q A * q.outerField none F) : Outer → ℝ) z := by
  have hrate := seedLinearized_wave_rate h hW hR
  have hw : (seedTrialOpWave q A : Outer → ℝ) z =
      seedTrialOpFarWeight q z.1 * seedTrialOpFarGap q A z := hW.apply h.norm
  have hr : (seedTrialOpWaveRate q A : Outer → ℝ) z =
      seedTrialOpFarWeight q z.1 * seedTrialOpFarGapRate q A z := hR.apply h.norm
  obtain ⟨z₂, z₁⟩ := seedLinearized_far_zero q A z
  have hd₂ (k n : Frame) : (seedTrialOpHat₂ q A V k n : Outer → ℝ) z = seedTrialOpFarWeight q z.1 *
      (1 / 2 * (seedTrialOpFarC₂ q q.α A V k n z - seedTrialOpFarC₂ q q.α 0 0 k n z) -
        if k = none ∧ n = none then seedTrialOpFarGap q A z else 0) := by
    refine ((h₂ k n).apply h.norm).trans ?_
    rw [← z₂, seedTrialOpFarD₂]
    ring
  have hd₁ (k : Frame) : (seedTrialOpHat₁ q A V k : Outer → ℝ) z = seedTrialOpFarWeight q z.1 *
      (q.ε / 2 * (seedTrialOpFarC₁ q q.α A V k z - seedTrialOpFarC₁ q q.α 0 0 k z) -
        if k = none then seedTrialOpFarGapRate q A z else 0) := by
    refine ((h₁ k).apply h.norm).trans ?_
    rw [← z₁, seedTrialOpFarD₁]
    ring
  let ev : Smooth →ₐ[ℝ] ℝ :=
    (Pi.evalAlgHom ℝ (fun _ : Outer => ℝ) z).comp (joinedSmoothAlgebra Outer).val
  let K : Frame → Frame → ℝ := fun k n => ev (seedTrialOpHatApply q k (seedTrialOpHatApply q n F))
  let s : Frame → ℝ := fun k => ev (seedTrialOpHatApply q k F)
  have s₂ (C : Frame → Frame → ℝ) (g : ℝ) :
      ∑ k, ∑ n, (C k n - if k = none ∧ n = none then g else 0) * K k n =
        ∑ k, ∑ n, C k n * K k n - g * K none none := by
    simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul, ite_and, sum_ite_irrel, sum_ite_eq',
      sum_const_zero, Finset.mem_univ, ite_true]
  have s₁ (C : Frame → ℝ) (g : ℝ) : ∑ k, (C k - if k = none then g else 0) * s k =
      ∑ k, C k * s k - g * s none := by
    simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq', Finset.mem_univ, ite_true]
  have hev (G : Smooth) : (G : Outer → ℝ) z = ev G := rfl
  rw [smallOuter_seedTrialOpFarE]
  refine (hev _).trans ?_
  rw [hev (q.outerField none (seedTrialOpWave q A * q.outerField none F)), Derivation.leibniz]
  simp only [map_add, map_sub, map_mul, map_sum, smul_eq_mul]
  change (∑ k, ∑ n, (seedTrialOpHat₂ q A V k n : Outer → ℝ) z * K k n +
      ∑ k, (seedTrialOpHat₁ q A V k : Outer → ℝ) z * s k) +
    ((seedTrialOpWave q A : Outer → ℝ) z * (K none none - ev (q.outerField none (q.outerField none F))) +
      (seedTrialOpWaveRate q A : Outer → ℝ) z * (s none - ev (q.outerField none F)) -
        (seedTrialOpTurnField q : Outer → ℝ) z *
          (q.outerField (some none) (seedTrialOpWave q A) : Outer → ℝ) z * ev (q.outerField none F)) =
    _ - ((seedTrialOpWave q A : Outer → ℝ) z * ev (q.outerField none (q.outerField none F)) +
      ev (q.outerField none F) * (q.outerField none (seedTrialOpWave q A) : Outer → ℝ) z)
  have e₂ : ∑ k, ∑ n, (seedTrialOpHat₂ q A V k n : Outer → ℝ) z * K k n =
      seedTrialOpFarWeight q z.1 * (1 / 2 * (∑ k, ∑ n, seedTrialOpFarC₂ q q.α A V k n z * K k n -
        ∑ k, ∑ n, seedTrialOpFarC₂ q q.α 0 0 k n z * K k n) - seedTrialOpFarGap q A z * K none none) := by
    have h₃ (k n : Frame) : (seedTrialOpHat₂ q A V k n : Outer → ℝ) z * K k n = seedTrialOpFarWeight q z.1 *
        ((1 / 2 * (seedTrialOpFarC₂ q q.α A V k n z - seedTrialOpFarC₂ q q.α 0 0 k n z) -
          if k = none ∧ n = none then seedTrialOpFarGap q A z else 0) * K k n) := by
      rw [hd₂, mul_assoc]
    have h₄ : ∑ k, ∑ n, 1 / 2 * (seedTrialOpFarC₂ q q.α A V k n z - seedTrialOpFarC₂ q q.α 0 0 k n z) * K k n =
        1 / 2 * (∑ k, ∑ n, seedTrialOpFarC₂ q q.α A V k n z * K k n -
          ∑ k, ∑ n, seedTrialOpFarC₂ q q.α 0 0 k n z * K k n) := by
      simp only [mul_sub, sub_mul, sum_sub_distrib, mul_assoc, mul_sum]
    simp only [h₃, ← mul_sum]
    rw [s₂ fun k n => 1 / 2 * (seedTrialOpFarC₂ q q.α A V k n z - seedTrialOpFarC₂ q q.α 0 0 k n z), h₄]
  have e₁ : ∑ k, (seedTrialOpHat₁ q A V k : Outer → ℝ) z * s k =
      seedTrialOpFarWeight q z.1 * (q.ε / 2 * (∑ k, seedTrialOpFarC₁ q q.α A V k z * s k -
        ∑ k, seedTrialOpFarC₁ q q.α 0 0 k z * s k) - seedTrialOpFarGapRate q A z * s none) := by
    have h₃ (k : Frame) : (seedTrialOpHat₁ q A V k : Outer → ℝ) z * s k = seedTrialOpFarWeight q z.1 *
        ((q.ε / 2 * (seedTrialOpFarC₁ q q.α A V k z - seedTrialOpFarC₁ q q.α 0 0 k z) -
          if k = none then seedTrialOpFarGapRate q A z else 0) * s k) := by
      rw [hd₁, mul_assoc]
    have h₄ : ∑ k, q.ε / 2 * (seedTrialOpFarC₁ q q.α A V k z - seedTrialOpFarC₁ q q.α 0 0 k z) * s k =
        q.ε / 2 * (∑ k, seedTrialOpFarC₁ q q.α A V k z * s k - ∑ k, seedTrialOpFarC₁ q q.α 0 0 k z * s k) := by
      simp only [mul_sub, sub_mul, sum_sub_distrib, mul_assoc, mul_sum]
    simp only [h₃, ← mul_sum]
    rw [s₁ fun k => q.ε / 2 * (seedTrialOpFarC₁ q q.α A V k z - seedTrialOpFarC₁ q q.α 0 0 k z), h₄]
  rw [e₂, e₁, hrate, hw, hr]
  change _ = seedTrialOpFarWeight q z.1 *
    ((1 / 2 * ∑ k, ∑ n, seedTrialOpFarC₂ q q.α A V k n z * K k n +
        q.ε / 2 * ∑ k, seedTrialOpFarC₁ q q.α A V k z * s k) -
      (1 / 2 * ∑ k, ∑ n, seedTrialOpFarC₂ q q.α 0 0 k n z * K k n +
        q.ε / 2 * ∑ k, seedTrialOpFarC₁ q q.α 0 0 k z * s k)) - _
  ring

end Apply

end NLW

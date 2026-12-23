module

public import NLW.Acoustic.SeedLinearizedRadialAlgebra
public import NLW.Acoustic.SeedLinearizedRadial
public import NLW.Acoustic.SeedTrialOpFarPart
import NLW.Radial.DirectionalLinearOuterFamily
import NLW.Radial.JoinedLinearDefsOuterField
import NLW.Radial.OuterCoefficientExtension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outer prescription at the radial background is `L_x`

Section 5.2, (5.14) and (5.3), Section 6.1 and Section 6.5. For `0.85 < κ < K` the operator with the
coefficients of the outer prescription at the radial background, without correction and without
trial field, applied to `d_b⁻¹ F` in the shifted phase and multiplied by `d_b ε² / 2`, is the
operator `L_x` of the joined problem.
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

/-- The operator of the outer prescription with the parameter `α`, the base correction `A` and the
trial field `V`, times `d_b ε² / 2`, at a point. -/
@[expose] noncomputable def seedLinearizedFar (q : JoinedParams) (A V F : Smooth) (z : Outer) : ℝ :=
  1 / 2 * ∑ k, ∑ l, seedTrialOpFarC₂ q q.α A V k l z *
      (seedTrialOpHatApply q k (seedTrialOpHatApply q l F) : Outer → ℝ) z +
    q.ε / 2 * ∑ k, seedTrialOpFarC₁ q q.α A V k z * (seedTrialOpHatApply q k F : Outer → ℝ) z

section Derivatives

variable {q : JoinedParams}

/-- The radial derivative of a radial function. -/
theorem seedLinearized_outerField_radialOf {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {g' : ℝ} {z : Outer}
    (h : HasDerivAt g g' z.1) : (q.outerField none (seedTrialOpRadialOf g) : Outer → ℝ) z = g' := by
  have h₁ := hasDerivAt_joinedSmoothRadial (seedTrialOpRadialOf g) z.1 z.2
  exact h₁.unique (h.congr_of_eventuallyEq (Eventually.of_forall fun x =>
    coe_seedTrialOpRadialOf hg (x, z.2)))

/-- The other fields vanish on radial functions. -/
theorem seedLinearized_outerField_radialOf_some {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (n : Option (Fin 3)) :
    q.outerField (some n) (seedTrialOpRadialOf g) = 0 := by
  have h (z : Outer) (v : Cell) :
      fderiv ℝ (seedTrialOpRadialOf g : Outer → ℝ) z (0, v) = 0 := by
    have h₁ : (seedTrialOpRadialOf g : Outer → ℝ) = fun z => g z.1 :=
      funext fun z => coe_seedTrialOpRadialOf hg z
    have h₂ : HasFDerivAt (fun z : Outer => g z.1)
        ((fderiv ℝ g z.1).comp (ContinuousLinearMap.fst ℝ ℝ Cell)) z :=
      HasFDerivAt.comp z ((hg.differentiable (by simp)) z.1).hasFDerivAt hasFDerivAt_fst
    rw [h₁, h₂.fderiv]
    exact map_zero (fderiv ℝ g z.1)
  refine Subtype.ext (funext fun z => ?_)
  match n with
  | none => exact (q.outerField_time_eq_fderiv _ z).trans (h z (q.Ω, 0))
  | some i => exact (q.outerField_rotation_apply i _ z).trans (h z (0, _))

private theorem outerField_time_radial (F : Smooth) : q.outerField (some none) (q.outerField none F) =
    q.outerField none (q.outerField (some none) F) := by
  change q.Ω.1 • joinedSmoothLetter q.S (Sum.inl 0) (joinedSmoothRadial F) +
    q.Ω.2 • joinedSmoothLetter q.S (Sum.inl 1) (joinedSmoothRadial F) =
      joinedSmoothRadial (q.Ω.1 • joinedSmoothLetter q.S (Sum.inl 0) F +
        q.Ω.2 • joinedSmoothLetter q.S (Sum.inl 1) F)
  rw [map_add, Derivation.map_smul, Derivation.map_smul, joinedSmoothRadial_letter,
    joinedSmoothRadial_letter]

private theorem outerField_rotation_radial (i : Fin 3) (F : Smooth) :
    q.outerField (some (some i)) (q.outerField none F) =
      q.outerField none (q.outerField (some (some i)) F) :=
  (joinedSmoothRadial_letter q.S (Sum.inr i) F).symm

private theorem outerField_rotation_time (i : Fin 3) (F : Smooth) :
    q.outerField (some (some i)) (q.outerField (some none) F) =
      q.outerField (some none) (q.outerField (some (some i)) F) := by
  have h (j : Fin 2) : joinedSmoothLetter q.S (Sum.inr i) (joinedSmoothLetter q.S (Sum.inl j) F) =
      joinedSmoothLetter q.S (Sum.inl j) (joinedSmoothLetter q.S (Sum.inr i) F) :=
    joinedSmoothLetter_torus q.S j (Sum.inr i) F
  change joinedSmoothLetter q.S (Sum.inr i) (q.Ω.1 • joinedSmoothLetter q.S (Sum.inl 0) F +
    q.Ω.2 • joinedSmoothLetter q.S (Sum.inl 1) F) = _
  rw [map_add, Derivation.map_smul, Derivation.map_smul, h, h]
  rfl

/-- The value at a point. -/
private noncomputable def ev (z : Outer) : Smooth →ₐ[ℝ] ℝ :=
  (Pi.evalAlgHom ℝ (fun _ : Outer => ℝ) z).comp (joinedSmoothAlgebra Outer).val

/-- The field `ε ∂_κ` with the amplitude. -/
theorem seedLinearized_hatApply_none (F : Smooth) : seedTrialOpHatApply q none F =
    q.outerField none F - seedTrialOpTurnField q * q.outerField (some none) F -
      seedTrialOpGrowthField q * F := by
  rw [seedTrialOpHatApply_none]
  simp only [seedTrialOpTilt, seedTrialOpHatRate, ite_mul, zero_mul, sum_ite_eq', Finset.mem_univ,
    ite_true]
  ring

/-- The other fields. -/
theorem seedLinearized_hatApply_some (n : Option (Fin 3)) (F : Smooth) :
    seedTrialOpHatApply q (some n) F = q.outerField (some n) F := by
  simp [seedTrialOpHatApply, seedTrialOpHatFrame, seedTrialOpHatRate]

end Derivatives

section Values

variable {q : JoinedParams} {M : ℕ} (hq : SeedTrialOpFarAll (M + 1) q)

include hq

private theorem turn_some (n : Option (Fin 3)) : q.outerField (some n) (seedTrialOpTurnField q) = 0 := by
  rw [seedTrialOpTurnField, Derivation.map_smul,
    seedLinearized_outerField_radialOf_some (contDiff_seedTrialOpFarTurn hq), smul_zero]

private theorem growth_some (n : Option (Fin 3)) :
    q.outerField (some n) (seedTrialOpGrowthField q) = 0 := by
  rw [seedTrialOpGrowthField, map_neg, Derivation.map_smul,
    seedLinearized_outerField_radialOf_some (contDiff_seedTrialOpFarGrowth hq), smul_zero, neg_zero]

/-- The derivatives along the fields of the equation commute with those along `∂_κ` and in the slow
time. -/
theorem seedLinearized_hatApply_comm (F : Smooth) :
    (∀ k, seedTrialOpHatApply q none (seedTrialOpHatApply q k F) =
      seedTrialOpHatApply q k (seedTrialOpHatApply q none F)) ∧
    ∀ k, seedTrialOpHatApply q (some none) (seedTrialOpHatApply q k F) =
      seedTrialOpHatApply q k (seedTrialOpHatApply q (some none) F) := by
  have h₀ (n : Option (Fin 3)) : seedTrialOpHatApply q none (seedTrialOpHatApply q (some n) F) =
      seedTrialOpHatApply q (some n) (seedTrialOpHatApply q none F) := by
    simp only [seedLinearized_hatApply_none, seedLinearized_hatApply_some, map_sub, Derivation.leibniz,
      turn_some hq, growth_some hq, smul_eq_mul, mul_zero, add_zero]
    match n with
    | none => rw [outerField_time_radial]
    | some i => rw [outerField_rotation_radial, outerField_rotation_time]
  refine ⟨fun k => ?_, fun k => ?_⟩
  · match k with
    | none => rfl
    | some n => exact h₀ n
  · match k with
    | none => exact (h₀ none).symm
    | some none => rfl
    | some (some i) =>
      simp only [seedLinearized_hatApply_some]
      exact (outerField_rotation_time i F).symm

variable {z : Outer} (h₁ : 17 / 20 < 1 + q.ε * z.1) (h₂ : 1 + q.ε * z.1 < q.K)

include h₁ h₂

private theorem far_near : ∀ᶠ x in 𝓝 z.1, SeedTrialOpFar (M + 1) q x ∧ seedTrialOpFarCut q x = 1 := by
  have hc : ContinuousAt (fun x : ℝ => 1 + q.ε * x) z.1 := by fun_prop
  filter_upwards [hc.eventually (lt_mem_nhds h₁), hc.eventually (gt_mem_nhds h₂)] with x h₃ h₄
  exact ⟨hq x (by linarith only [h₃]) (by linarith only [h₄, q.K_pos]),
    seedTrialOpFarCut_eq_one h₃.le h₄.le⟩

/-- Section 5.2, (5.14) and (5.3): the outer prescription at the radial background, applied to
`d_b⁻¹ F` in the shifted phase and normalized, is `L_x F` for `0.85 < κ < K`.
-/
theorem seedLinearizedFar_zero (P₁ : Smooth) (τ : ℝ) (F : Smooth) :
    seedLinearizedFar q 0 0 F z = ((q.calculus P₁ τ).L F : Outer → ℝ) z := by
  have hnear := far_near hq h₁ h₂
  obtain ⟨hf, hcut⟩ := hnear.self_of_nhds
  have hα := q.alpha_pos
  have hε := q.eps_pos
  have hκ := hf.height_pos
  have hsc := hf.small_scale
  set κ := seedTrialOpFarHeight q z.1 with hκdef
  set v := q.v (radialXi q.α q.L κ) with hv
  set w := deriv q.v (radialXi q.α q.L κ) with hw
  have hcb := q.coefficient_bounds (radialXi q.α q.L κ)
  have hv₁ : 1 - v ^ 2 ≠ 0 := hcb.1.ne'
  have hA : radialA q.α v ≠ 0 := hcb.2.1.ne'
  have hd : 1 - q.α * q.L * κ ≠ 0 := by linarith only [hsc]
  -- the derivatives in `x`
  have dκ : HasDerivAt (seedTrialOpFarHeight q) q.ε z.1 := by
    have h₂ := ((hasDerivAt_id' z.1).const_mul q.ε).const_add 1
    rwa [mul_one] at h₂
  have dv : HasDerivAt (fun x => q.v (radialXi q.α q.L (seedTrialOpFarHeight q x)))
      (-(q.ε / (2 * κ)) * w) z.1 := by
    have h₃ : HasDerivAt q.v w (radialXi q.α q.L κ) :=
      ((q.slope.smooth.differentiable (by simp)) _).hasDerivAt
    exact (HasDerivAt.comp (h₂ := q.v) z.1 h₃ hf.linearized_hasDerivAt_xi).congr_deriv (mul_comm _ _)
  have dP₀ : HasDerivAt (joinedOuterP q.ε q.ℓ q.α q.v) (deriv (joinedOuterP q.ε q.ℓ q.α q.v) z.1) z.1 :=
    (q.contDiff_outerP.differentiable (by simp) _).hasDerivAt
  have dP : deriv (joinedOuterP q.ε q.ℓ q.α q.v) z.1 =
      q.ε * (radialA q.α v + 2 * q.α * v * w / (1 - v ^ 2) ^ 2) := by
    have h₃ : HasDerivAt (radialA q.α) (-(4 * q.α * v / (1 - v ^ 2) ^ 2)) v := by
      have h₄ : HasDerivAt (fun v : ℝ => v ^ 2) (2 * v) v := by simpa using hasDerivAt_pow 2 v
      refine (((h₄.const_mul (1 + 2 * q.α)).const_sub 1).fun_div (h₄.const_sub 1) hv₁).congr_deriv ?_
      field_simp
      ring
    have h₄ := dκ.mul (HasDerivAt.comp (h₂ := radialA q.α) z.1 h₃ dv)
    have h₅ := dP₀.unique (h₄.congr_of_eventuallyEq (hnear.mono fun x hx =>
      hx.1.linearized_principal_eq))
    rw [h₅]
    change q.ε * radialA q.α v + κ * _ = _
    field_simp
    ring
  set P := joinedOuterP q.ε q.ℓ q.α q.v z.1 with hP
  set P' := deriv (joinedOuterP q.ε q.ℓ q.α q.v) z.1 with hP'
  let c := (1 + q.α * q.L * κ) / (1 - q.α * q.L * κ)
  have dc : HasDerivAt (fun x => (1 + q.α * q.L * seedTrialOpFarHeight q x) /
      (1 - q.α * q.L * seedTrialOpFarHeight q x))
        (q.ε * (4 * (q.α * q.L * κ) / (1 - q.α * q.L * κ) ^ 2) / (2 * κ)) z.1 := by
    refine (((dκ.const_mul (q.α * q.L)).const_add 1).fun_div
      ((dκ.const_mul (q.α * q.L)).const_sub 1) hd).congr_deriv ?_
    change (q.α * q.L * q.ε * (1 - q.α * q.L * κ) - (1 + q.α * q.L * κ) * -(q.α * q.L * q.ε)) /
      (1 - q.α * q.L * κ) ^ 2 = _
    have := hκ.ne'
    field_simp
    ring
  -- the phase and the amplitude
  let T : ℝ → ℝ := fun x => seedTrialOpFarCut q x * seedTrialOpFarTurn q x
  let G : ℝ → ℝ := fun x => seedTrialOpFarCut q x * seedTrialOpFarGrowth q x
  let Rb : ℝ → ℝ := fun x => seedTrialOpFarCut q x * seedTrialOpFarRatio q x
  have sT : ContDiff ℝ ∞ T := contDiff_seedTrialOpFarTurn hq
  have sG : ContDiff ℝ ∞ G := contDiff_seedTrialOpFarGrowth hq
  have sR : ContDiff ℝ ∞ Rb := contDiff_seedTrialOpFarCut_mul (seedTrialOpFarPoly_ratio M) hq
  have dT := (sT.differentiable (by simp) z.1).hasDerivAt
  have dG := (sG.differentiable (by simp) z.1).hasDerivAt
  have dR := (sR.differentiable (by simp) z.1).hasDerivAt
  have hT₀ : 2 * P * (q.α * T z.1) = (1 + 2 * q.α) * v - √(1 + 2 * q.α) := by
    change 2 * P * (q.α * (seedTrialOpFarCut q z.1 * _)) = _
    rw [hcut, one_mul]
    exact hf.linearized_principal_mul_turn
  have hG₀ : 2 * P * (q.α * G z.1) = q.ε * (c - √(1 + 2 * q.α) * (1 - q.α)) := by
    change 2 * P * (q.α * (seedTrialOpFarCut q z.1 * _)) = _
    rw [hcut, one_mul]
    exact hf.linearized_principal_mul_growth
  have hT₁ : 2 * (P' * (q.α * T z.1) + P * (q.α * deriv T z.1)) =
      (1 + 2 * q.α) * (-(q.ε / (2 * κ)) * w) := by
    have h₃ := (dP₀.mul (dT.const_mul q.α)).const_mul 2
    refine h₃.unique (((dv.const_mul (1 + 2 * q.α)).sub_const (√(1 + 2 * q.α))).congr_of_eventuallyEq
      (hnear.mono fun x hx => ?_))
    change 2 * (joinedOuterP q.ε q.ℓ q.α q.v x * (q.α * (seedTrialOpFarCut q x * _))) = _
    rw [hx.2, one_mul]
    linear_combination hx.1.linearized_principal_mul_turn
  have hG₁ : 2 * (P' * (q.α * G z.1) + P * (q.α * deriv G z.1)) =
      q.ε * (q.ε * (4 * (q.α * q.L * κ) / (1 - q.α * q.L * κ) ^ 2) / (2 * κ)) := by
    have h₃ := (dP₀.mul (dG.const_mul q.α)).const_mul 2
    refine h₃.unique (((dc.sub_const (radialConjugationB q.α)).const_mul q.ε).congr_of_eventuallyEq
      (hnear.mono fun x hx => ?_))
    change 2 * (joinedOuterP q.ε q.ℓ q.α q.v x * (q.α * (seedTrialOpFarCut q x * _))) = _
    rw [hx.2, one_mul]
    linear_combination hx.1.linearized_principal_mul_growth
  have hR₀ : q.α * (κ * Rb z.1) = 1 - v := by
    change q.α * (κ * (seedTrialOpFarCut q z.1 * _)) = _
    rw [hcut, one_mul]
    exact hf.linearized_mul_ratio
  have hR₁ : q.α * (κ * (κ * (q.ε⁻¹ * deriv Rb z.1))) = 1 / 2 * w - (1 - v) := by
    have h₃ := (dκ.mul dR).const_mul q.α
    have h₄ := h₃.unique ((dv.const_sub 1).congr_of_eventuallyEq (hnear.mono fun x hx => by
      change q.α * (seedTrialOpFarHeight q x * (seedTrialOpFarCut q x * _)) = _
      rw [hx.2, one_mul, hx.1.linearized_mul_ratio]))
    change q.α * (q.ε * Rb z.1 + κ * deriv Rb z.1) = _ at h₄
    have h₅ : q.ε * (q.α * (κ * Rb z.1)) + q.α * (κ * (κ * deriv Rb z.1)) = q.ε * (1 / 2 * w) := by
      have h₆ : q.ε * (q.α * (κ * Rb z.1)) + q.α * (κ * (κ * deriv Rb z.1)) =
          κ * (q.α * (q.ε * Rb z.1 + κ * deriv Rb z.1)) := by ring
      rw [h₆, h₄]
      have := hκ.ne'
      field_simp
    rw [hR₀] at h₅
    have h₇ : q.α * (κ * (κ * (q.ε⁻¹ * deriv Rb z.1))) = q.ε⁻¹ * (q.α * (κ * (κ * deriv Rb z.1))) := by
      ring
    rw [h₇, eq_sub_of_add_eq' h₅]
    field_simp
  -- the values of the fields
  have vT : ev z (seedTrialOpTurnField q) = q.α * T z.1 :=
    congrArg (q.α * ·) (coe_seedTrialOpRadialOf sT z)
  have vG : ev z (seedTrialOpGrowthField q) = -(q.α * G z.1) :=
    congrArg (fun t => -(q.α * t)) (coe_seedTrialOpRadialOf sG z)
  have vT' : ev z (q.outerField none (seedTrialOpTurnField q)) = q.α * deriv T z.1 := by
    rw [seedTrialOpTurnField, Derivation.map_smul]
    exact congrArg (q.α * ·) (seedLinearized_outerField_radialOf sT dT)
  have vG' : ev z (q.outerField none (seedTrialOpGrowthField q)) = -(q.α * deriv G z.1) := by
    rw [seedTrialOpGrowthField, map_neg, Derivation.map_smul]
    exact congrArg (fun t => -(q.α * t)) (seedLinearized_outerField_radialOf sG dG)
  set f := ev z F with hf₀
  set fx := ev z (q.outerField none F) with hfx
  set f0 := ev z (q.outerField (some none) F) with hf0
  set fxx := ev z (q.outerField none (q.outerField none F)) with hfxx
  set fx0 := ev z (q.outerField none (q.outerField (some none) F)) with hfx0
  set f00 := ev z (q.outerField (some none) (q.outerField (some none) F)) with hf00
  set lap := ev z (∑ i, q.outerField (some (some i)) (q.outerField (some (some i)) F)) with hlap
  -- the second derivatives of the argument
  let K : Frame → Frame → ℝ := fun k l => ev z (seedTrialOpHatApply q k (seedTrialOpHatApply q l F))
  let s : Frame → ℝ := fun k => ev z (seedTrialOpHatApply q k F)
  have s₀ : s none = fx - q.α * T z.1 * f0 + q.α * G z.1 * f := by
    simp only [s, seedLinearized_hatApply_none, map_sub, map_mul, vT, vG]
    ring
  have K₀ : K none none = fxx - q.α * deriv T z.1 * f0 - 2 * (q.α * T z.1) * fx0 +
      q.α * deriv G z.1 * f + 2 * (q.α * G z.1) * fx + (q.α * T z.1) ^ 2 * f00 -
        2 * (q.α * T z.1) * (q.α * G z.1) * f0 + (q.α * G z.1) ^ 2 * f := by
    simp only [K, seedLinearized_hatApply_none, map_sub, Derivation.leibniz, turn_some hq,
      growth_some hq, mul_zero, add_zero, smul_eq_mul, map_add, map_mul, vT, vG, vT', vG',
      outerField_time_radial, ← hf₀, ← hfx, ← hf0, ← hfxx, ← hfx0, ← hf00]
    ring
  have K₁ : K (some none) none = fx0 - q.α * T z.1 * f00 + q.α * G z.1 * f0 := by
    simp only [K, seedLinearized_hatApply_none, seedLinearized_hatApply_some, map_sub,
      Derivation.leibniz, turn_some hq, growth_some hq, mul_zero, add_zero, smul_eq_mul, map_mul, vT,
      vG, outerField_time_radial, ← hf0, ← hfx0, ← hf00]
    ring
  have K₂ : K (some none) (some none) = f00 := by
    simp only [K, seedLinearized_hatApply_some, ← hf00]
  have K₃ : ∑ i, K (some (some i)) (some (some i)) = lap := by
    simp only [K, seedLinearized_hatApply_some, hlap, map_sum]
  -- the jet of the background
  let u : Frame → ℝ := seedTrialOpFirstAt q 0 z
  let H : Frame → Frame → ℝ := seedTrialOpSecondAt q 0 z
  have hw₀ : seedTrialOpTrialAt q 0 z = 0 := by
    funext n
    rw [seedTrialOpTrialAt, seedTrialOpShellTrial_zero]
    rfl
  have hS (n : Frame) : seedTrialOpShellFirst q 0 n =
      if n = none then (1 / 2 : ℝ) • seedTrialOpRatioField q else 0 := by
    rw [seedTrialOpShellFirst, map_zero, smul_zero, add_zero]
  have hu : u none = 1 / 2 * Rb z.1 := by
    change (seedTrialOpShellFirst q 0 none : Outer → ℝ) z = _
    rw [hS, ite_eq_left rfl]
    exact congrArg (1 / 2 * ·) (coe_seedTrialOpRadialOf sR z)
  have hu' (n : Option (Fin 3)) : u (some n) = 0 := by
    change (seedTrialOpShellFirst q 0 (some n) : Outer → ℝ) z = _
    rw [hS, ite_eq_right (by simp)]
    rfl
  have hD (n : Option (Fin 3)) : q.outerField (some n) (seedTrialOpRatioField q) = 0 :=
    seedLinearized_outerField_radialOf_some sR n
  have hH : H none none = 1 / 2 * (q.ε⁻¹ * deriv Rb z.1) := by
    change ev z (q.ε⁻¹ • seedTrialOpHat q none (seedTrialOpShellFirst q 0 none)) = _
    rw [hS, ite_eq_left rfl, map_smul, Derivation.map_smul, map_smul, seedTrialOpHat_none, hD, mul_zero,
      sub_zero]
    have h₃ : ev z (q.outerField none (seedTrialOpRatioField q)) = deriv Rb z.1 :=
      seedLinearized_outerField_radialOf (q := q) sR dR
    rw [h₃, smul_eq_mul, smul_eq_mul]
    ring
  have hH₁ (n : Option (Fin 3)) : H none (some n) = 0 := by
    change ev z (q.ε⁻¹ • seedTrialOpHat q none (seedTrialOpShellFirst q 0 (some n))) = _
    rw [hS, ite_eq_right (by simp), map_zero, smul_zero, map_zero]
  have hH' (k : Option (Fin 3)) (n : Frame) : H (some k) n = 0 := by
    change ev z (q.ε⁻¹ • seedTrialOpHat q (some k) (seedTrialOpShellFirst q 0 n)) = _
    rw [hS]
    split_ifs
    · change ev z (q.ε⁻¹ • q.outerField (some k) _) = 0
      rw [Derivation.map_smul, hD, smul_zero, smul_zero, map_zero]
    · rw [map_zero, smul_zero, map_zero]
  obtain ⟨hc₀, hc₁⟩ := seedLinearized_hatApply_comm hq F
  have e₂ : ∑ k, ∑ l, seedTrialOpFarC₂ q q.α 0 0 k l z * K k l =
      seedTrialOpPrincipal q.α q.L κ (seedTrialOpInvOf u 0) (seedTrialOpArgOf u 0 0 K) := by
    rw [← seedLinearized_principal_eq_sum q.α q.L κ u (fun k => congrArg (ev z) (hc₀ k))
      fun k => congrArg (ev z) (hc₁ k)]
    simp only [seedTrialOpFarC₂, hw₀, add_zero]
    rfl
  have e₁ : ∑ k, seedTrialOpFarC₁ q q.α 0 0 k z * s k =
      seedTrialOpVariation q.α q.L κ (seedTrialOpInvOf u H) (seedTrialOpArgOf u H s 0) := by
    rw [← seedLinearized_variation_eq_sum]
    simp only [seedTrialOpFarC₁, hw₀]
    rfl
  have hAv : radialA q.α v * (1 - v ^ 2) = 1 - (1 + 2 * q.α) * v ^ 2 := div_mul_cancel₀ _ hv₁
  have hAv' : 1 - 2 * q.α * v ^ 2 / (1 - v ^ 2) = radialA q.α v := by
    rw [radialA, eq_div_iff hv₁, sub_mul, div_mul_cancel₀ _ hv₁]
    ring
  have hleft : seedLinearizedFar q 0 0 F z =
      1 / 2 * ∑ k, ∑ l, seedTrialOpFarC₂ q q.α 0 0 k l z * K k l +
        q.ε / 2 * ∑ k, seedTrialOpFarC₁ q q.α 0 0 k z * s k := rfl
  have hright : ((q.calculus P₁ τ).L F : Outer → ℝ) z = P' * fx + P * fxx + √(1 + 2 * q.α) * fx0 -
      q.ε * (√(1 + 2 * q.α) * (1 - q.α)) * fx + 1 / 4 * (joinedOuterB q.ε q.ℓ q.α z.1 * lap) -
        joinedOuterQ q.ε q.ℓ q.α q.v z.1 * f := by
    have h₃ : (joinedSmoothRadial (joinedSmoothRadialFunction _ q.contDiff_outerP *
        q.outerField none F) : Outer → ℝ) z = P' * fx + P * fxx :=
      (hasDerivAt_joinedSmoothRadial _ z.1 z.2).unique
        (dP₀.mul (hasDerivAt_joinedSmoothRadial (q.outerField none F) z.1 z.2))
    rw [q.outerOperator_eq, ← h₃, outerField_time_radial]
    rfl
  rw [hleft, hright, e₂, e₁, seedLinearized_principal_radial hα.ne' hκ.ne' hR₀ hv₁ hu hu',
    seedLinearized_variation_radial hα.ne' hκ.ne' hR₀ hv₁ hR₁ (c := c) rfl hd hu hu' hH hH' hH₁,
    hf.linearized_potential_eq, hf.linearized_angular_eq, hAv', K₀, K₁, K₂, K₃, s₀]
  have hs : √(1 + 2 * q.α) ^ 2 = 1 + 2 * q.α := Real.sq_sqrt (by linarith only [hα])
  have hcc : c ^ 2 = 1 + 4 * (q.α * q.L * κ) / (1 - q.α * q.L * κ) ^ 2 := by
    simp only [c]
    field_simp
    ring
  have hode : radialA q.α v * w = 2 * (1 - q.α) - 2 * v * c := hf.linearized_ode
  have halg := seedLinearized_conjugation_algebra (b := (1 - q.α * q.L) ^ 2 / (1 - q.α * q.L * κ) ^ 2)
    (lap := lap) (f := f) (fx := fx) (f0 := f0) (fxx := fxx) (fx0 := fx0) (f00 := f00) hκ.ne' hA
      hf.linearized_principal_eq hAv hs hode hcc hT₀ hG₀ hT₁ hG₁
  rw [← halg, show angularCoeff q.α q.L κ = (1 - q.α * q.L) ^ 2 / (1 - q.α * q.L * κ) ^ 2 from
    div_pow _ _ _, show joinedOuterP q.ε q.ℓ q.α q.v z.1 = κ * radialA q.α v from
      hf.linearized_principal_eq, dP]
  have := hκ.ne'
  field_simp
  ring

end Values

end NLW

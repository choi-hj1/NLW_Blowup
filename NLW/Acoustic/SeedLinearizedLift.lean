module

public import NLW.Acoustic.SeedLinearizedLetter
public import NLW.Acoustic.SeedLinearizedRadial
public import NLW.Acoustic.SeedTrialOpHat
import NLW.Acoustic.GraphTrialSeedBackground
import NLW.Radial.DirectionalLinearOuterFamily
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The outer variables along an orbit

Section 3.1, (3.5), Section 5.1, (5.3) and Section 2.1, (2.12). A smooth function `W(x, Θ, y)` gives
a function of `(a, κ, y)`, where `a` is the slow time, on the orbit of the clock through a point of
the torus, with the phase of the radial background and the factor `exp (-γ a)`. Its derivatives
along `∂_κ`, `∂_a` and the rotations divided by the radius are the functions of the same form given
by the fields `seedTrialOpHat`, with `∂_Ω - ε γ` in place of `∂_Ω`, divided by `ε`.
-/

public section

open Filter Finset Set
open scoped BigOperators ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Cell" => Angles × Space
local notation "Outer" => ℝ × Cell
local notation "Chart" => ℝ × ℝ × Space
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Frame" => Option (Option (Fin 3))

/-- The interval `0.85 < κ < K` on which the coefficients of the outer prescription are not cut off. -/
structure SeedLinearizedHeight (q : JoinedParams) (κ : ℝ) : Prop where
  lower : 17 / 20 < κ
  upper : κ < q.K

namespace SeedLinearizedHeight

variable {q : JoinedParams} {κ : ℝ} (h : SeedLinearizedHeight q κ)

include h

theorem pos : 0 < κ := by linarith only [h.lower]

theorem eventually : ∀ᶠ κ' in 𝓝 κ, SeedLinearizedHeight q κ' := by
  filter_upwards [lt_mem_nhds h.lower, gt_mem_nhds h.upper] with κ' h₁ h₂ using ⟨h₁, h₂⟩

omit h in
theorem height_eq : seedTrialOpFarHeight q ((κ - 1) / q.ε) = κ := by
  rw [seedTrialOpFarHeight, mul_div_cancel₀ _ q.eps_pos.ne', add_sub_cancel]

theorem far {M : ℕ} (hq : SeedTrialOpFarAll M q) : SeedTrialOpFar M q ((κ - 1) / q.ε) := by
  have h₁ : 1 + q.ε * ((κ - 1) / q.ε) = κ := height_eq
  refine hq _ ?_ ?_ <;> rw [h₁]
  · linarith only [h.lower]
  · linarith only [h.upper, q.K_pos]

theorem cut_eq_one : seedTrialOpFarCut q ((κ - 1) / q.ε) = 1 := by
  have h₁ : 1 + q.ε * ((κ - 1) / q.ε) = κ := height_eq
  exact seedTrialOpFarCut_eq_one (by rw [h₁]; exact h.lower.le) (by rw [h₁]; exact h.upper.le)

end SeedLinearizedHeight

section Point

variable (q : JoinedParams) (Θ : Angles)

/-- The outer variables of the point with the clock `a` and the null height `κ` in the direction `y`. -/
@[expose] noncomputable def seedLinearizedPoint (p : Chart) : Outer :=
  ((p.2.1 - 1) / q.ε, Θ + p.1 • (q.ε⁻¹ • q.Ω) - q.phaseAt (radialXi q.α q.L p.2.1) • q.Ω, p.2.2)

/-- A smooth function of the outer variables along the orbit, with an exponential factor. -/
@[expose] noncomputable def seedLinearizedLift (γ : ℝ) (W : Smooth) (p : Chart) : ℝ :=
  Real.exp (-(γ * p.1)) * (W : Outer → ℝ) (seedLinearizedPoint q Θ p)

/-- The field `seedTrialOpHat` with `∂_Ω - ε γ` in place of `∂_Ω` in the direction of the clock. -/
@[expose] noncomputable def seedLinearizedHat (γ : ℝ) (k : Frame) (W : Smooth) : Smooth :=
  seedTrialOpHat q k W - if k = some none then (q.ε * γ) • W else 0

variable {q Θ}

theorem seedLinearizedHat_zero (k : Frame) (W : Smooth) :
    seedLinearizedHat q 0 k W = seedTrialOpHat q k W := by
  rw [seedLinearizedHat, mul_zero, zero_smul, ite_self, sub_zero]

variable {M : ℕ} (hq : SeedTrialOpFarAll (M + 1) q) {p : Chart} (hp : SeedLinearizedHeight q p.2.1)

include hq hp

/-- The value of the derivative of the phase. -/
theorem seedLinearized_coe_turnField_point :
    (seedTrialOpTurnField q : Outer → ℝ) (seedLinearizedPoint q Θ p) =
      q.α * seedTrialOpFarTurn q ((p.2.1 - 1) / q.ε) := by
  change q.α * (seedTrialOpRadialOf _ : Outer → ℝ) _ = _
  rw [coe_seedTrialOpRadialOf (contDiff_seedTrialOpFarTurn hq)]
  change q.α * (seedTrialOpFarCut q ((p.2.1 - 1) / q.ε) * _) = _
  rw [hp.cut_eq_one, one_mul]
  rfl

private theorem hasDerivAt_phase_height : HasDerivAt (fun κ => q.phaseAt (radialXi q.α q.L κ))
    (q.ε⁻¹ * (q.α * seedTrialOpFarTurn q ((p.2.1 - 1) / q.ε))) p.2.1 := by
  have h₁ := (hp.far hq).linearized_hasDerivAt_phase
  have h₂ : HasDerivAt (fun κ : ℝ => (κ - 1) / q.ε) (1 / q.ε) p.2.1 :=
    ((hasDerivAt_id' p.2.1).sub_const 1).div_const q.ε
  have h₃ := HasDerivAt.comp (h₂ := fun x => q.phaseAt (radialXi q.α q.L (seedTrialOpFarHeight q x)))
    p.2.1 h₁ h₂
  refine (h₃.congr_of_eventuallyEq (Eventually.of_forall fun κ => ?_)).congr_deriv ?_
  · change _ = q.phaseAt (radialXi q.α q.L (1 + q.ε * ((κ - 1) / q.ε)))
    rw [mul_div_cancel₀ _ q.eps_pos.ne', add_sub_cancel]
  · rw [one_div, mul_comm]

/-- The derivative of the point along a line. -/
private theorem hasDerivAt_point (v : Chart) :
    HasDerivAt (fun t : ℝ => seedLinearizedPoint q Θ (p + t • v))
      (q.ε⁻¹ * v.2.1, (v.1 * q.ε⁻¹ - v.2.1 * (q.ε⁻¹ *
        (q.α * seedTrialOpFarTurn q ((p.2.1 - 1) / q.ε)))) • q.Ω, v.2.2) 0 := by
  have hl (a b : ℝ) : HasDerivAt (fun t : ℝ => a + t * b) b 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a
  have h₁ : HasDerivAt (fun t : ℝ => (p.2.1 + t * v.2.1 - 1) / q.ε) (q.ε⁻¹ * v.2.1) 0 := by
    refine (((hl p.2.1 v.2.1).sub_const 1).div_const q.ε).congr_deriv ?_
    rw [div_eq_mul_inv, mul_comm]
  have h₂ : HasDerivAt (fun t : ℝ => (p.1 + t * v.1) • (q.ε⁻¹ • q.Ω)) (v.1 • (q.ε⁻¹ • q.Ω)) 0 :=
    (hl p.1 v.1).smul_const _
  have h₃ : HasDerivAt (fun t : ℝ => q.phaseAt (radialXi q.α q.L (p.2.1 + t * v.2.1)))
      (q.ε⁻¹ * (q.α * seedTrialOpFarTurn q ((p.2.1 - 1) / q.ε)) * v.2.1) 0 := by
    have h := hasDerivAt_phase_height hq hp
    exact h.comp_of_eq 0 (hl p.2.1 v.2.1) (by rw [zero_mul, add_zero])
  have h₄ : HasDerivAt (fun t : ℝ => p.2.2 + t • v.2.2) v.2.2 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v.2.2).const_add p.2.2
  refine (h₁.prodMk (((h₂.const_add Θ).sub (h₃.smul_const q.Ω)).prodMk h₄)).congr_deriv ?_
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  change v.1 • (q.ε⁻¹ • q.Ω) - _ • q.Ω = _ • q.Ω
  rw [smul_smul, ← sub_smul]
  congr 1
  ring

omit hq in
theorem contDiffAt_seedLinearizedPoint : ContDiffAt ℝ ∞ (seedLinearizedPoint q Θ) p := by
  have hκ : ContDiffAt ℝ ∞ (fun p : Chart => p.2.1) p := contDiffAt_fst.comp p contDiffAt_snd
  have hξ : 0 < radialXi q.α q.L p.2.1 := q.radialXi_pos hp.pos (by linarith only [hp.upper, q.K_pos])
  have h₀ : ContDiffAt ℝ ∞ (q.phaseAt ∘ radialXi q.α q.L) p.2.1 :=
    (q.contDiffOn_phaseAt.contDiffAt (Ioi_mem_nhds hξ)).comp p.2.1
      (contDiffAt_radial_xi q.alpha_pos q.L_pos hp.pos)
  have h₁ : ContDiffAt ℝ ∞ (fun p : Chart => q.phaseAt (radialXi q.α q.L p.2.1)) p :=
    ContDiffAt.comp (g := q.phaseAt ∘ radialXi q.α q.L) p h₀ hκ
  exact ((hκ.sub contDiffAt_const).div_const _).prodMk (((contDiffAt_const.add
    (contDiffAt_fst.smul contDiffAt_const)).sub (h₁.smul contDiffAt_const)).prodMk
      (contDiffAt_snd.comp p contDiffAt_snd))

omit hq in
theorem contDiffAt_seedLinearizedLift (γ : ℝ) (W : Smooth) :
    ContDiffAt ℝ ∞ (seedLinearizedLift q Θ γ W) p :=
  ((contDiffAt_const.mul contDiffAt_fst).neg.exp).mul
    ((joinedSmoothAlgebra_contDiff W).contDiffAt.comp p (contDiffAt_seedLinearizedPoint hp))

/-- The derivatives along `∂_κ`, `∂_a` and the rotations of a function along the orbit. -/
theorem fderiv_seedLinearizedLift (γ : ℝ) (W : Smooth) (k : Frame) :
    fderiv ℝ (seedLinearizedLift q Θ γ W) p (seedLinearizedDirection (q.ε * q.S) p.2.2 k) =
      q.ε⁻¹ * seedLinearizedLift q Θ γ (seedLinearizedHat q γ k W) p := by
  have hd := ((contDiffAt_seedLinearizedLift (Θ := Θ) hp γ W).differentiableAt (by simp)).hasFDerivAt
  have hW (z : Outer) := ((joinedSmoothAlgebra_contDiff W).differentiable (by simp) z).hasFDerivAt
  have hε := q.eps_pos.ne'
  -- the derivative along a line
  have key (v : Chart) : fderiv ℝ (seedLinearizedLift q Θ γ W) p v =
      Real.exp (-(γ * p.1)) * (fderiv ℝ (W : Outer → ℝ) (seedLinearizedPoint q Θ p)
        (q.ε⁻¹ * v.2.1, (v.1 * q.ε⁻¹ - v.2.1 * (q.ε⁻¹ *
          (q.α * seedTrialOpFarTurn q ((p.2.1 - 1) / q.ε)))) • q.Ω, v.2.2) -
            γ * v.1 * (W : Outer → ℝ) (seedLinearizedPoint q Θ p)) := by
    have h₁ : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p
    have h₂ := hd.comp_hasDerivAt_of_eq (0 : ℝ) h₁ (by rw [zero_smul, add_zero])
    have h₃ := (hW _).comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_point (Θ := Θ) hq hp v)
      (by rw [zero_smul, add_zero])
    have h₄ : HasDerivAt (fun t : ℝ => Real.exp (-(γ * (p.1 + t * v.1))))
        (Real.exp (-(γ * p.1)) * -(γ * v.1)) 0 := by
      have h : HasDerivAt (fun t : ℝ => -(γ * (p.1 + t * v.1))) (-(γ * v.1)) 0 := by
        simpa using ((((hasDerivAt_id' (0 : ℝ)).mul_const v.1).const_add p.1).const_mul γ).fun_neg
      simpa using h.exp
    refine h₂.unique ((h₄.mul h₃).congr_deriv ?_)
    simp only [Function.comp_apply, zero_smul, add_zero, zero_mul]
    ring
  have hT := seedLinearized_coe_turnField_point (Θ := Θ) hq hp
  have e₀ := q.outerField_radial_apply W (seedLinearizedPoint q Θ p)
  have e₁ := q.outerField_time_eq_fderiv W (seedLinearizedPoint q Θ p)
  rw [key]
  match k with
  | none =>
    have h₁ : (q.ε⁻¹ * 1, (0 * q.ε⁻¹ - 1 * (q.ε⁻¹ * (q.α * seedTrialOpFarTurn q
        ((p.2.1 - 1) / q.ε)))) • q.Ω, (0 : Space)) = q.ε⁻¹ • ((1, 0, 0) : Outer) -
          (q.ε⁻¹ * (q.α * seedTrialOpFarTurn q ((p.2.1 - 1) / q.ε))) • ((0, q.Ω, 0) : Outer) := by
      refine Prod.ext (by simp) (Prod.ext ?_ (by simp))
      simp
    change Real.exp _ * (fderiv ℝ (W : Outer → ℝ) _ (q.ε⁻¹ * 1, (0 * q.ε⁻¹ - 1 * _) • q.Ω, 0) -
      γ * 0 * _) = q.ε⁻¹ * (Real.exp _ * ((q.outerField none W : Outer → ℝ) _ -
        (seedTrialOpTurnField q : Outer → ℝ) _ * (q.outerField (some none) W : Outer → ℝ) _ - 0))
    rw [h₁, map_sub, map_smul, map_smul, ← e₀, ← e₁, hT, smul_eq_mul, smul_eq_mul]
    ring
  | some none =>
    have h₁ : (q.ε⁻¹ * 0, (1 * q.ε⁻¹ - 0 * (q.ε⁻¹ * (q.α * seedTrialOpFarTurn q
        ((p.2.1 - 1) / q.ε)))) • q.Ω, (0 : Space)) = q.ε⁻¹ • ((0, q.Ω, 0) : Outer) := by
      refine Prod.ext (by simp) (Prod.ext ?_ (by simp))
      simp
    change Real.exp _ * (fderiv ℝ (W : Outer → ℝ) _ (q.ε⁻¹ * 0, (1 * q.ε⁻¹ - 0 * _) • q.Ω, 0) -
      γ * 1 * _) = q.ε⁻¹ * (Real.exp _ * ((q.outerField (some none) W : Outer → ℝ) _ -
        q.ε * γ * (W : Outer → ℝ) _))
    rw [h₁, map_smul, ← e₁, smul_eq_mul]
    field_simp
  | some (some i) =>
    have e₂ := q.outerField_rotation_apply i W (seedLinearizedPoint q Θ p)
    have h₁ : (q.ε⁻¹ * 0, (0 * q.ε⁻¹ - 0 * (q.ε⁻¹ * (q.α * seedTrialOpFarTurn q
        ((p.2.1 - 1) / q.ε)))) • q.Ω, (q.ε * q.S)⁻¹ • joinedRotation i p.2.2) =
          q.ε⁻¹ • ((0, 0, q.S⁻¹ • joinedRotation i p.2.2) : Outer) := by
      refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
      change _ = q.ε⁻¹ • (q.S⁻¹ • joinedRotation i p.2.2)
      rw [smul_smul, mul_inv]
    change Real.exp _ * (fderiv ℝ (W : Outer → ℝ) _ (q.ε⁻¹ * 0, (0 * q.ε⁻¹ - 0 * _) • q.Ω,
      (q.ε * q.S)⁻¹ • joinedRotation i p.2.2) - γ * 0 * _) =
        q.ε⁻¹ * (Real.exp _ * ((q.outerField (some (some i)) W : Outer → ℝ) _ - 0))
    rw [h₁, map_smul, e₂, smul_eq_mul]
    change Real.exp _ * (q.ε⁻¹ * fderiv ℝ (W : Outer → ℝ) _ (0, 0, q.S⁻¹ • joinedRotation i p.2.2) -
      _) = q.ε⁻¹ * (Real.exp _ * (fderiv ℝ (W : Outer → ℝ) _
        (0, 0, q.S⁻¹ • joinedRotation i p.2.2) - 0))
    ring

end Point

/-- The iterated derivatives as derivatives of the first ones along the fields. -/
theorem seedLinearizedIterated_eq {J : ℝ} {G : Chart → ℝ} {p : Chart} (hG : ContDiffAt ℝ 2 G p)
    (k l : Frame) : seedLinearizedIterated J G p.1 p.2.1 p.2.2 k l =
      fderiv ℝ (fun p : Chart => fderiv ℝ G p (seedLinearizedDirection J p.2.2 l)) p
        (seedLinearizedDirection J p.2.2 k) := by
  have h₁ : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) p) p :=
    ((hG.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  match l with
  | none =>
    have h := (h₁.clm_apply (hasFDerivAt_const ((0, 1, 0) : Chart) p)).fderiv
    change _ = fderiv ℝ (fun p : Chart => fderiv ℝ G p (0, 1, 0)) p _
    rw [h]
    match k with
    | none => simp [seedLinearizedIterated, seedLinearizedDirection]
    | some none => simp [seedLinearizedIterated, seedLinearizedDirection]
    | some (some i) => simp [seedLinearizedIterated, seedLinearizedDirection]
  | some none =>
    have h := (h₁.clm_apply (hasFDerivAt_const ((1, 0, 0) : Chart) p)).fderiv
    change _ = fderiv ℝ (fun p : Chart => fderiv ℝ G p (1, 0, 0)) p _
    rw [h]
    match k with
    | none => simp [seedLinearizedIterated, seedLinearizedDirection]
    | some none => simp [seedLinearizedIterated, seedLinearizedDirection]
    | some (some i) => simp [seedLinearizedIterated, seedLinearizedDirection]
  | some (some j) =>
    let T : Chart →L[ℝ] Chart := (ContinuousLinearMap.inr ℝ ℝ (ℝ × Space)).comp
      ((ContinuousLinearMap.inr ℝ ℝ Space).comp ((J⁻¹ • joinedRotation j).comp
        ((ContinuousLinearMap.snd ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space)))))
    have hT (p : Chart) : T p = (0, 0, J⁻¹ • joinedRotation j p.2.2) := rfl
    have h := (h₁.clm_apply T.hasFDerivAt).fderiv
    change _ = fderiv ℝ (fun p : Chart => fderiv ℝ G p (0, 0, J⁻¹ • joinedRotation j p.2.2)) p _
    simp only [← hT]
    rw [h]
    have h₂ (w : Chart) : ((fderiv ℝ G p).comp T + (fderiv ℝ (fderiv ℝ G) p).flip (T p)) w =
        fderiv ℝ (fderiv ℝ G) p w (T p) + fderiv ℝ G p (T w) := add_comm _ _
    rw [h₂]
    have h₀ : fderiv ℝ G p (0, 0, 0) = 0 := map_zero _
    match k with
    | none => simp [seedLinearizedIterated, seedLinearizedDirection, hT, h₀]
    | some none => simp [seedLinearizedIterated, seedLinearizedDirection, hT, h₀]
    | some (some i) => rfl

end NLW

module

public import NLW.Acoustic.SeedLinearizedLift
public import NLW.Acoustic.SeedLinearizedRadialOperator
public import NLW.Acoustic.JoinedLinearShiftedRead
import NLW.Acoustic.BaseFamilySeedEstFirst
import NLW.Acoustic.GraphTrialSeedBackground
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The jets of the seed along an orbit in the outer variables

Section 3.1, (3.5), Section 5.1, (5.3) and Section 6.1. For `0.85 < κ < K` the graph `G_b + A` along
an orbit of the clock has the derivatives `seedTrialOpShellFirst`, `seedTrialOpShellSecond` along
`∂_κ`, `∂_a` and the scaled rotations. The function `exp (-γ a) d_b⁻¹ F`, where `a` is the slow
time, has the derivatives given by the fields `seedTrialOpHatApply` with `∂_Ω - ε γ` in place of
`∂_Ω`, times `d_b⁻¹`; in the statement each derivative of this function is divided by `ε`.
-/

public section

open Filter Finset Set
open scoped BigOperators ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Outer" => ℝ × Slow
local notation "Chart" => ℝ × ℝ × Space
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Frame" => Option (Option (Fin 3))

/-- The derivative `seedTrialOpHatApply` with `∂_Ω - ε γ` in place of `∂_Ω` in the direction of the
clock. -/
@[expose] noncomputable def seedLinearizedHatApply (q : JoinedParams) (γ : ℝ) (k : Frame) (F : Smooth) :
    Smooth := seedTrialOpHatApply q k F - if k = some none then (q.ε * γ) • F else 0

theorem seedLinearizedHatApply_smul (q : JoinedParams) (γ c : ℝ) (k : Frame) (F : Smooth) :
    seedLinearizedHatApply q γ k (c • F) = c • seedLinearizedHatApply q γ k F := by
  have h : seedTrialOpHatApply q k (c • F) = c • seedTrialOpHatApply q k F := by
    simp only [seedTrialOpHatApply, Derivation.map_smul, mul_smul_comm, smul_add, smul_sum]
  rw [seedLinearizedHatApply, seedLinearizedHatApply, h, smul_sub]
  split_ifs
  · rw [smul_comm]
  · rw [smul_zero]

section Amplitude

variable {q : JoinedParams} {M : ℕ} (hq : SeedTrialOpFarAll (M + 1) q)

include hq

/-- The reciprocal amplitude of the outer prescription is the one of the joined problem. -/
theorem seedTrialOpFarDamp_eq {κ : ℝ} (h₁ : 17 / 20 < κ) (h₂ : κ ≤ q.K) :
    seedTrialOpFarDamp q ((κ - 1) / q.ε) = (q.amplitudeAt (radialXi q.α q.L κ))⁻¹ := by
  let D : ℝ → ℝ := seedTrialOpFarDamp q
  let E : ℝ → ℝ := fun x => q.amplitudeAt (radialXi q.α q.L (seedTrialOpFarHeight q x))
  let x := (κ - 1) / q.ε
  have hx : seedTrialOpFarHeight q x = κ := SeedLinearizedHeight.height_eq
  have hr : seedTrialOpFarHeight q q.right = q.K := SeedLinearizedHeight.height_eq
  have hxr : x ≤ q.right := div_le_div_of_nonneg_right (by linarith only [h₂]) q.eps_pos.le
  -- the product `D (d_b)` is constant on `[x, right]`
  have hin (t : ℝ) (ht : t ∈ Icc x q.right) : SeedTrialOpFar (M + 1) q t ∧ seedTrialOpFarCut q t = 1 := by
    have h₃ : κ ≤ 1 + q.ε * t := by
      rw [← hx]
      exact (add_le_add_iff_left 1).2 (mul_le_mul_of_nonneg_left ht.1 q.eps_pos.le)
    have h₄ : 1 + q.ε * t ≤ q.K := by
      rw [← hr]
      exact (add_le_add_iff_left 1).2 (mul_le_mul_of_nonneg_left ht.2 q.eps_pos.le)
    exact ⟨hq t (by linarith only [h₁, h₃]) (by linarith only [h₄, q.K_pos]),
      seedTrialOpFarCut_eq_one (h₁.le.trans h₃) h₄⟩
  have hE (t : ℝ) : E t ≠ 0 := (q.amplitudeAt_pos _).ne'
  have hd (t : ℝ) (ht : t ∈ Icc x q.right) : HasDerivAt (fun t => D t * ((E t)⁻¹)⁻¹) 0 t := by
    obtain ⟨hf, hc⟩ := hin t ht
    have h₃ := hasDerivAt_seedTrialOpFarDamp hq t
    have h₄ := hf.linearized_hasDerivAt_amplitude_inv.fun_inv (inv_ne_zero (hE t))
    refine (h₃.mul h₄).congr_deriv ?_
    rw [hc]
    change q.α * (1 * seedTrialOpFarGrowth q t) * D t * ((E t)⁻¹)⁻¹ +
      D t * (-(q.α * seedTrialOpFarGrowth q t * (E t)⁻¹) / (E t)⁻¹ ^ 2) = 0
    have := hE t
    field_simp
    ring
  have hconst := constant_of_has_deriv_right_zero (f := fun t => D t * ((E t)⁻¹)⁻¹)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) q.right ⟨hxr, le_rfl⟩
  have hD₁ : D q.right = 1 := by
    change Real.exp (∫ s in q.right..q.right, _) = 1
    rw [intervalIntegral.integral_same, Real.exp_zero]
  have hE₁ : E q.right = 1 := by
    change Real.exp (∫ u in q.xiCut..radialXi q.α q.L (seedTrialOpFarHeight q q.right), _) = 1
    rw [hr]
    change Real.exp (∫ u in q.xiCut..q.xiCut, _) = 1
    rw [intervalIntegral.integral_same, Real.exp_zero]
  change D q.right * ((E q.right)⁻¹)⁻¹ = D x * ((E x)⁻¹)⁻¹ at hconst
  rw [hD₁, hE₁, inv_one, inv_one, one_mul, inv_inv] at hconst
  have hEx : E x = q.amplitudeAt (radialXi q.α q.L κ) := by
    change q.amplitudeAt (radialXi q.α q.L (seedTrialOpFarHeight q x)) = _
    rw [hx]
  rw [← hEx]
  exact eq_inv_of_mul_eq_one_left hconst.symm

/-- The derivative of `d_b⁻¹ F` along the fields of the equation. -/
theorem seedTrialOpHat_damp (k : Frame) (F : Smooth) :
    seedTrialOpHat q k (seedTrialOpDampField q * F) =
      seedTrialOpDampField q * seedTrialOpHatApply q k F := by
  have hs := contDiff_seedTrialOpFarDamp hq
  have h₁ (n : Option (Fin 3)) : q.outerField (some n) (seedTrialOpDampField q) = 0 :=
    seedLinearized_outerField_radialOf_some hs n
  have h₂ : q.outerField none (seedTrialOpDampField q) =
      -(seedTrialOpGrowthField q * seedTrialOpDampField q) := by
    refine Subtype.ext (funext fun z => ?_)
    refine (seedLinearized_outerField_radialOf hs (hasDerivAt_seedTrialOpFarDamp hq z.1)).trans ?_
    change _ = -(-(q.α * (seedTrialOpRadialOf _ : Outer → ℝ) z) * (seedTrialOpRadialOf _ : Outer → ℝ) z)
    rw [coe_seedTrialOpRadialOf (contDiff_seedTrialOpFarGrowth hq), coe_seedTrialOpRadialOf hs]
    ring
  match k with
  | none =>
    rw [seedTrialOpHat_none, seedLinearized_hatApply_none]
    simp only [Derivation.leibniz, h₁, h₂, smul_eq_mul, mul_zero, add_zero]
    ring
  | some n =>
    rw [seedLinearized_hatApply_some]
    change q.outerField (some n) _ = _
    simp only [Derivation.leibniz, h₁, smul_eq_mul, mul_zero, add_zero]

/-- The same with the shift. -/
theorem seedLinearizedHat_damp (γ : ℝ) (k : Frame) (F : Smooth) :
    seedLinearizedHat q γ k (seedTrialOpDampField q * F) =
      seedTrialOpDampField q * seedLinearizedHatApply q γ k F := by
  rw [seedLinearizedHat, seedTrialOpHat_damp hq, seedLinearizedHatApply, mul_sub]
  split_ifs
  · rw [mul_smul_comm]
  · rw [mul_zero]

end Amplitude

section Jets

variable {q : JoinedParams} {M : ℕ} (hq : SeedTrialOpFarAll (M + 1) q) {p : Chart}
  (hp : SeedLinearizedHeight q p.2.1) (Θ : Angles)

include hq hp

omit hq in
private theorem eventually_height : ∀ᶠ p' : Chart in 𝓝 p, SeedLinearizedHeight q p'.2.1 :=
  (continuous_fst.comp continuous_snd).continuousAt.eventually hp.eventually

/-- The first and second derivatives of `exp (-γ a) d_b⁻¹ F`. -/
theorem seedLinearized_lift_jets (γ : ℝ) (F : Smooth) :
    (∀ k, seedLinearizedFirst (q.ε * q.S) (seedLinearizedLift q Θ γ (seedTrialOpDampField q * F))
        p.1 p.2.1 p.2.2 k = q.ε⁻¹ * seedLinearizedLift q Θ γ
          (seedTrialOpDampField q * seedLinearizedHatApply q γ k F) p) ∧
      ∀ k l, seedLinearizedIterated (q.ε * q.S)
        (seedLinearizedLift q Θ γ (seedTrialOpDampField q * F)) p.1 p.2.1 p.2.2 k l =
          q.ε⁻¹ * (q.ε⁻¹ * seedLinearizedLift q Θ γ (seedTrialOpDampField q *
            seedLinearizedHatApply q γ k (seedLinearizedHatApply q γ l F)) p) := by
  have h₁ {p : Chart} (hp : SeedLinearizedHeight q p.2.1) (F : Smooth) (k : Frame) :
      fderiv ℝ (seedLinearizedLift q Θ γ (seedTrialOpDampField q * F)) p
        (seedLinearizedDirection (q.ε * q.S) p.2.2 k) = q.ε⁻¹ * seedLinearizedLift q Θ γ
          (seedTrialOpDampField q * seedLinearizedHatApply q γ k F) p := by
    rw [fderiv_seedLinearizedLift hq hp, seedLinearizedHat_damp hq]
  refine ⟨fun k => h₁ hp F k, fun k l => ?_⟩
  rw [seedLinearizedIterated_eq ((contDiffAt_seedLinearizedLift hp γ _).of_le (by simp))]
  have h₂ : (fun p : Chart => fderiv ℝ (seedLinearizedLift q Θ γ (seedTrialOpDampField q * F)) p
      (seedLinearizedDirection (q.ε * q.S) p.2.2 l)) =ᶠ[𝓝 p] fun p => q.ε⁻¹ *
        seedLinearizedLift q Θ γ (seedTrialOpDampField q * seedLinearizedHatApply q γ l F) p :=
    (eventually_height hp).mono fun p' hp' => h₁ hp' F l
  rw [h₂.fderiv_eq, fderiv_const_mul
    ((contDiffAt_seedLinearizedLift hp γ _).differentiableAt (by simp))]
  exact congrArg (q.ε⁻¹ * ·) (h₁ hp _ k)

/-- The first and second derivatives of `G_b + A` along the orbit. -/
theorem seedLinearized_graph_jets_outer {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hgv : deriv g = q.v)
    (A : Smooth) :
    let U : Chart → ℝ := fun p => seedRadialPotential q.α q.L g p.2.1 + seedLinearizedLift q Θ 0 A p
    ContDiffAt ℝ 2 U p ∧
      (∀ k, seedLinearizedFirst (q.ε * q.S) U p.1 p.2.1 p.2.2 k =
        seedLinearizedLift q Θ 0 (seedTrialOpShellFirst q A k) p) ∧
      ∀ k l, seedLinearizedIterated (q.ε * q.S) U p.1 p.2.1 p.2.2 k l =
        seedLinearizedLift q Θ 0 (seedTrialOpShellSecond q A k l) p := by
  intro U
  have hc {p : Chart} (hp : SeedLinearizedHeight q p.2.1) : ContDiffAt ℝ 2 U p :=
    ((contDiffAt_seedRadialPotential q.alpha_pos q.L_pos hp.pos hg).comp p
      (contDiffAt_fst.comp p contDiffAt_snd)).add (contDiffAt_seedLinearizedLift hp 0 A) |>.of_le
        (by simp)
  have lift_add (W W' : Smooth) (p : Chart) : seedLinearizedLift q Θ 0 (W + W') p =
      seedLinearizedLift q Θ 0 W p + seedLinearizedLift q Θ 0 W' p := mul_add _ _ _
  have lift_smul (c : ℝ) (W : Smooth) (p : Chart) : seedLinearizedLift q Θ 0 (c • W) p =
      c * seedLinearizedLift q Θ 0 W p := mul_left_comm _ _ _
  have h₁ {p : Chart} (hp : SeedLinearizedHeight q p.2.1) (k : Frame) :
      fderiv ℝ U p (seedLinearizedDirection (q.ε * q.S) p.2.2 k) =
        seedLinearizedLift q Θ 0 (seedTrialOpShellFirst q A k) p := by
    have hf := hp.far hq
    have hv : HasDerivAt g (q.v (radialXi q.α q.L p.2.1)) (radialXi q.α q.L p.2.1) := by
      rw [← hgv]
      exact ((hg.differentiable (by simp)) _).hasDerivAt
    have hb := hasDerivAt_seedRadialPotential (g := g) q.alpha_pos q.L_pos hp.pos hv
    have hb' : HasFDerivAt (fun p : Chart => seedRadialPotential q.α q.L g p.2.1)
        ((radialRatio q.α q.L q.v (radialXi q.α q.L p.2.1) / 2) •
          (ContinuousLinearMap.fst ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))) p :=
      hb.comp_hasFDerivAt p ((ContinuousLinearMap.fst ℝ ℝ Space).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))).hasFDerivAt
    have hl := ((contDiffAt_seedLinearizedLift (Θ := Θ) hp 0 A).differentiableAt (by simp)).hasFDerivAt
    have hUd : HasFDerivAt U _ p := hb'.add hl
    rw [hUd.fderiv]
    change radialRatio q.α q.L q.v (radialXi q.α q.L p.2.1) / 2 *
      (seedLinearizedDirection (q.ε * q.S) p.2.2 k).2.1 + fderiv ℝ _ p _ = _
    rw [fderiv_seedLinearizedLift hq hp, seedLinearizedHat_zero, seedTrialOpShellFirst, lift_add,
      lift_smul]
    congr 1
    have hR : (seedTrialOpRatioField q : Outer → ℝ) (seedLinearizedPoint q Θ p) =
        radialRatio q.α q.L q.v (radialXi q.α q.L p.2.1) := by
      rw [seedTrialOpRatioField,
        coe_seedTrialOpRadialOf (contDiff_seedTrialOpFarCut_mul (seedTrialOpFarPoly_ratio M) hq)]
      change seedTrialOpFarCut q ((p.2.1 - 1) / q.ε) * seedTrialOpFarRatio q ((p.2.1 - 1) / q.ε) = _
      rw [hp.cut_eq_one, one_mul, hf.linearized_ratio_eq, SeedLinearizedHeight.height_eq]
    match k with
    | none =>
      rw [ite_eq_left rfl, lift_smul, seedLinearizedLift, hR, zero_mul, neg_zero, Real.exp_zero]
      change _ / 2 * 1 = _
      ring
    | some none =>
      rw [ite_eq_right (by simp)]
      change _ / 2 * 0 = _ * 0
      rw [mul_zero, mul_zero]
    | some (some i) =>
      rw [ite_eq_right (by simp)]
      change _ / 2 * 0 = _ * 0
      rw [mul_zero, mul_zero]
  refine ⟨hc hp, fun k => h₁ hp k, fun k l => ?_⟩
  rw [seedLinearizedIterated_eq (hc hp)]
  have h₂ : (fun p : Chart => fderiv ℝ U p (seedLinearizedDirection (q.ε * q.S) p.2.2 l)) =ᶠ[𝓝 p]
      seedLinearizedLift q Θ 0 (seedTrialOpShellFirst q A l) :=
    (eventually_height hp).mono fun p' hp' => h₁ hp' l
  rw [h₂.fderiv_eq, fderiv_seedLinearizedLift hq hp, seedLinearizedHat_zero, seedTrialOpShellSecond,
    lift_smul]

end Jets

/-- The radius of the sphere in the scaled equation is `ε S`. -/
theorem seedLinearized_nullSphereRadius_eq (q : JoinedParams) :
    nullSphereRadius (q.α * q.L) = q.ε * q.S := by
  have h : q.S = Real.sinh (radialXi q.α q.L 1) / q.ε := rfl
  rw [h, mul_div_cancel₀ _ q.eps_pos.ne', sinh_radialXi_eq q.alpha_pos q.L_pos one_pos, mul_one]
  rfl

end NLW

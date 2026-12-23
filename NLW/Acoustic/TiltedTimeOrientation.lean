module

public import NLW.Acoustic.TiltedTimeForm
public import NLW.Acoustic.OutwardFoliationLorentz
import NLW.Angular.ConeSurface
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The time orientation of the tilted graphs and the spheres

Section 4.1, (4.8), and Section 6.2, (6.6). On a sphere `‖y‖ = r` let the levels of a periodic
function `g`, increasing along the rays, and the round spheres both be spacelike. Then the
differentials of `g` and of `‖y‖ ^ 2` lie in the same half of the timelike cone: at a maximum of `g`
over the angles and the sphere they are positive multiples of each other, two timelike covectors are
never orthogonal, and the product of the angles with the sphere is connected. Consequently every
nontrivial combination with nonnegative coefficients is timelike.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "rad" => (outwardFoliationRadius (E := ℝ × ℝ))

variable {α δ : ℝ} {rate : Angles} {base g : Slow → ℝ} {r : ℝ}

/-- The principal form of the shifted operator paired with two covectors. -/
def tiltedPolarForm (α δ : ℝ) (rate : Angles) (base : Slow → ℝ) (z : Slow)
    (ξ η : Fin 4 → ℝ) : ℝ :=
  ∑ i, ∑ j, outwardFoliationPrincipal α δ rate base i j z * ξ i * η j

theorem tiltedPolarForm_combination (z : Slow) (ξ η : Fin 4 → ℝ) (a b : ℝ) :
    tiltedPolarForm α δ rate base z (a • ξ + b • η) (a • ξ + b • η) =
      a ^ 2 * tiltedPolarForm α δ rate base z ξ ξ +
        2 * (a * b) * tiltedPolarForm α δ rate base z ξ η +
          b ^ 2 * tiltedPolarForm α δ rate base z η η := by
  unfold tiltedPolarForm
  simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    outwardFoliationPrincipal_symm 1 0 z, outwardFoliationPrincipal_symm 2 0 z,
    outwardFoliationPrincipal_symm 3 0 z, outwardFoliationPrincipal_symm 2 1 z,
    outwardFoliationPrincipal_symm 3 1 z, outwardFoliationPrincipal_symm 3 2 z]
  ring

theorem tiltedPolarForm_smul_left (z : Slow) (ξ η : Fin 4 → ℝ) (a : ℝ) :
    tiltedPolarForm α δ rate base z (a • ξ) η = a * tiltedPolarForm α δ rate base z ξ η := by
  unfold tiltedPolarForm
  simp only [Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Two timelike covectors are never orthogonal. -/
theorem tiltedPolarForm_ne_zero {z : Slow} (hz : z ∈ outwardFoliationAdmissible rate base)
    {ξ η : Fin 4 → ℝ} (hξ : tiltedPolarForm α δ rate base z ξ ξ < 0)
    (hη : tiltedPolarForm α δ rate base z η η < 0) :
    tiltedPolarForm α δ rate base z ξ η ≠ 0 := by
  intro h₀
  obtain ⟨K, hK⟩ := exists_outwardFoliationPrincipal_quadratic α δ rate base z
  have hne : η ≠ 0 := by
    rintro rfl
    simp [tiltedPolarForm] at hη
  have h := outwardFoliation_energy_pos hz.1 hz.2
    (fun i j ↦ outwardFoliationPrincipal_symm (α := α) (δ := δ) (rate := rate) (base := base) i j z)
      hK hξ hne
  change 0 < 2 * tiltedPolarForm α δ rate base z ξ η ^ 2 - tiltedPolarForm α δ rate base z ξ ξ *
    tiltedPolarForm α δ rate base z η η at h
  rw [h₀] at h
  have := mul_pos_of_neg_of_neg hξ hη
  linarith

/-- At a point where a function is maximal among the points of the sphere
`‖y‖ = r` and all angles, its differential is a multiple of the differential of
`‖y‖ ^ 2`. -/
private theorem gradient_of_max (hr : 0 < r) {z : Slow} (hz : ‖z.2‖ = r)
    (hg : DifferentiableAt ℝ g z) (hmax : ∀ x : Slow, ‖x.2‖ = r → g x ≤ g z) :
    fderiv ℝ g z = (fderiv ℝ g z (0, z.2) / (2 * r ^ 2)) • fderiv ℝ rad z := by
  have hy : z.2 ≠ 0 := norm_pos_iff.1 (hz.symm ▸ hr)
  let ρ : Slow → Slow := fun x ↦ (x.1, r • (sphereNormalize x.2 : Space))
  have hρz : ρ z = z := by
    refine Prod.ext rfl ?_
    change r • (sphereNormalize z.2 : Space) = z.2
    rw [coe_sphereNormalize_of_ne_zero hy, hz, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hρ : HasFDerivAt ρ _ z := hasFDerivAt_fst.prodMk ((HasFDerivAt.comp z
    (g := fun y : Space ↦ (sphereNormalize y : Space)) (f := fun x : Slow ↦ x.2)
      (hasFDerivAt_sphereNormalize hy) hasFDerivAt_snd).const_smul r)
  have hgρ : HasFDerivAt g (fderiv ℝ g z) (ρ z) := by
    rw [hρz]
    exact hg.hasFDerivAt
  have hloc : IsLocalMax (g ∘ ρ) z := Eventually.of_forall fun x ↦ by
    change g (ρ x) ≤ g (ρ z)
    rw [hρz]
    refine hmax _ ?_
    change ‖r • (sphereNormalize x.2 : Space)‖ = r
    rw [norm_smul, norm_sphereNormalize, mul_one, Real.norm_of_nonneg hr.le]
  have h₀ := hloc.hasFDerivAt_eq_zero (hgρ.comp z hρ)
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hv := DFunLike.congr_fun h₀ v
  change fderiv ℝ g z (v.1, r • (‖z.2‖⁻¹ • (v.2 - ⟪(sphereNormalize z.2 : Space), v.2⟫_ℝ •
    (sphereNormalize z.2 : Space)))) = 0 at hv
  rw [hz, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, coe_sphereNormalize_of_ne_zero hy, hz,
    real_inner_smul_left, smul_smul] at hv
  have hsplit : (v.1, v.2 - (r⁻¹ * ⟪z.2, v.2⟫_ℝ * r⁻¹) • z.2) =
      v - (r⁻¹ * ⟪z.2, v.2⟫_ℝ * r⁻¹) • ((0, z.2) : Slow) := by
    refine Prod.ext ?_ rfl
    simp
  rw [hsplit, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hv
  change _ = fderiv ℝ g z (0, z.2) / (2 * r ^ 2) * fderiv ℝ rad z v
  rw [fderiv_outwardFoliationRadius, hv]
  field_simp

/-- A continuous function without zeros on the product of the angles with a
sphere has a constant sign. -/
private theorem neg_of_sphere_continuous (hr : 0 < r) {B : Slow → ℝ}
    (hB : ContinuousOn B (univ ×ˢ sphere (0 : Space) r))
    (hB₀ : ∀ x : Slow, ‖x.2‖ = r → B x ≠ 0) {z z' : Slow} (hz : ‖z.2‖ = r) (hneg : B z < 0)
    (hz' : ‖z'.2‖ = r) : B z' < 0 := by
  have step {z z' : Slow} (hz : ‖z.2‖ = r) (hneg : B z < 0) (hz' : ‖z'.2‖ = r)
      (hne : z.2 + z'.2 ≠ 0) : B z' < 0 := by
    let γ : ℝ → Space := fun t ↦ (1 - t) • z.2 + t • z'.2
    let c : ℝ → Slow := fun t ↦ ((1 - t) • z.1 + t • z'.1, r • (sphereNormalize (γ t) : Space))
    have hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0 := by
      intro t ht h₀
      have h₁ : (1 - t) • z.2 = -(t • z'.2) := eq_neg_of_add_eq_zero_left h₀
      have h₂ := congrArg norm h₁
      rw [norm_neg, norm_smul, norm_smul, hz, hz', Real.norm_of_nonneg (sub_nonneg.2 ht.2),
        Real.norm_of_nonneg ht.1] at h₂
      have h₃ : 1 - t = t := mul_right_cancel₀ hr.ne' h₂
      have h₄ : t ≠ 0 := by
        rintro rfl
        norm_num at h₃
      change (1 - t) • z.2 + t • z'.2 = 0 at h₀
      rw [h₃, ← smul_add] at h₀
      exact hne ((smul_eq_zero.1 h₀).resolve_left h₄)
    have hγc : Continuous γ := by fun_prop
    have hc : ContinuousOn c (Icc 0 1) := by
      intro t ht
      have h₁ : ContinuousAt (fun t ↦ (sphereNormalize (γ t) : Space)) t :=
        ContinuousAt.comp (g := fun y : Space ↦ (sphereNormalize y : Space)) (f := γ)
          (contDiffAt_sphereNormalize (hγ t ht)).continuousAt hγc.continuousAt
      have h₂ : Continuous fun t : ℝ ↦ (1 - t) • z.1 + t • z'.1 := by fun_prop
      exact (h₂.continuousAt.prodMk (h₁.const_smul r)).continuousWithinAt
    have hcr (t : ℝ) : ‖(c t).2‖ = r := by
      change ‖r • (sphereNormalize (γ t) : Space)‖ = r
      rw [norm_smul, norm_sphereNormalize, mul_one, Real.norm_of_nonneg hr.le]
    have hnorm (x : Space) (hx : ‖x‖ = r) : r • (sphereNormalize x : Space) = x := by
      rw [coe_sphereNormalize_of_ne_zero (norm_pos_iff.1 (hx.symm ▸ hr)), hx, smul_smul,
        mul_inv_cancel₀ hr.ne', one_smul]
    have h0 : c 0 = z := Prod.ext (by simp [c]) (by simpa [c, γ] using hnorm z.2 hz)
    have h1 : c 1 = z' := Prod.ext (by simp [c]) (by simpa [c, γ] using hnorm z'.2 hz')
    by_contra hcon
    have hcont : ContinuousOn (B ∘ c) (Icc 0 1) :=
      hB.comp hc fun t _ ↦ ⟨mem_univ _, by simpa using hcr t⟩
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc zero_le_one hcont
      (show (0 : ℝ) ∈ Icc ((B ∘ c) 0) ((B ∘ c) 1) from
        ⟨by rw [comp_apply, h0]; exact hneg.le, by rw [comp_apply, h1]; exact not_lt.1 hcon⟩)
    exact hB₀ _ (hcr t) ht
  by_cases hne : z.2 + z'.2 ≠ 0
  · exact step hz hneg hz' hne
  have hopp : z'.2 = -z.2 := (neg_eq_of_add_eq_zero_right (not_not.1 hne)).symm
  obtain ⟨w, hw, hw₁, hw₂⟩ : ∃ w : Space, ‖w‖ = r ∧ z.2 + w ≠ 0 ∧ w + z'.2 ≠ 0 := by
    let e (i : Fin 3) : Space := r • EuclideanSpace.single i (1 : ℝ)
    have he (i : Fin 3) : ‖e i‖ = r := by simp [e, norm_smul, abs_of_pos hr]
    by_cases h : z.2 + e 0 ≠ 0 ∧ e 0 + z'.2 ≠ 0
    · exact ⟨e 0, he 0, h.1, h.2⟩
    have hz1 : z.2 1 = 0 := by
      rw [not_and_or, not_not, not_not, hopp] at h
      rcases h with h | h
      · simpa [e] using congrArg (fun v : Space ↦ v 1) h
      · simpa [e] using congrArg (fun v : Space ↦ v 1) h
    refine ⟨e 1, he 1, fun h' ↦ ?_, fun h' ↦ ?_⟩
    · have := congrArg (fun v : Space ↦ v 1) h'
      simp [e, hz1, hr.ne'] at this
    · rw [hopp] at h'
      have := congrArg (fun v : Space ↦ v 1) h'
      simp [e, hz1, hr.ne'] at this
  exact step (z := (z.1, w)) hw (step (z' := (z.1, w)) hz hneg hw hw₁) hz' hw₂

/-- Section 4.1 and Section 6.2: spacelike levels of a function increasing along the rays and
spacelike round spheres have the same time orientation. -/
theorem tiltedPolarForm_radius_neg (hr : 0 < r) (hbase : ContDiff ℝ 2 base)
    (hg : ∀ z : Slow, ‖z.2‖ = r → ContDiffAt ℝ 2 g z)
    (hper₁ : Periodic g ((1, 0), 0)) (hper₂ : Periodic g ((0, 1), 0))
    (hadm : ∀ z : Slow, ‖z.2‖ = r → z ∈ outwardFoliationAdmissible rate base)
    (hrad : ∀ z : Slow, ‖z.2‖ = r → 0 < fderiv ℝ g z (0, z.2))
    (h₁ : ∀ z : Slow, ‖z.2‖ = r → tiltedPolarForm α δ rate base z
      (outwardFoliationGradient rate g z) (outwardFoliationGradient rate g z) < 0)
    (h₂ : ∀ z : Slow, ‖z.2‖ = r → tiltedPolarForm α δ rate base z
      (outwardFoliationGradient rate rad z) (outwardFoliationGradient rate rad z) < 0)
    {z : Slow} (hz : ‖z.2‖ = r) :
    tiltedPolarForm α δ rate base z (outwardFoliationGradient rate g z)
      (outwardFoliationGradient rate rad z) < 0 := by
  let Z : Set Slow := univ ×ˢ sphere (0 : Space) r
  have hZ (x : Slow) : x ∈ Z ↔ ‖x.2‖ = r := by simp [Z]
  let B : Slow → ℝ := fun x ↦ tiltedPolarForm α δ rate base x
    (outwardFoliationGradient rate g x) (outwardFoliationGradient rate rad x)
  have hB : ContinuousOn B Z := by
    intro x hx
    have hx' := (hZ x).1 hx
    have hA (i j : Fin 4) : ContinuousAt (outwardFoliationPrincipal α δ rate base i j) x :=
      ((contDiffAt_outwardFoliation_coefficients (α := α) (δ := δ) (γ := 0) (k := 0) (hadm x hx')
        hbase.contDiffAt).1 i j).continuousAt
    have hg' (i : Fin 4) : ContinuousAt (fun x ↦ outwardFoliationGradient rate g x i) x :=
      ((hg x hx').fderiv_right (m := 1) le_rfl).continuousAt.clm_apply continuousAt_const
    have hq' (i : Fin 4) : ContinuousAt (fun x ↦ outwardFoliationGradient rate rad x i) x :=
      (((contDiff_outwardFoliationRadius (n := 2)).contDiffAt (x := x)).fderiv_right (m := 1)
        le_rfl).continuousAt.clm_apply continuousAt_const
    have hBx : ContinuousAt B x := tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
      ((hA i j).mul (hg' i)).mul (hq' j)
    exact hBx.continuousWithinAt
  -- a maximum of `g`
  let K : Set Slow := (Icc 0 1 ×ˢ Icc 0 1) ×ˢ sphere (0 : Space) r
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_sphere _ _)
  have hne : K.Nonempty := ⟨((0, 0), r • (sphereNormalize 0 : Space)),
    ⟨⟨by simp, by simp⟩, by simp [norm_smul, abs_of_pos hr]⟩⟩
  have hKr (x : Slow) (hx : x ∈ K) : ‖x.2‖ = r := by simpa using hx.2
  obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hne
    (fun x hx ↦ (hg x (hKr x hx)).continuousAt.continuousWithinAt)
  have hz₀r := hKr z₀ hz₀
  have hglob (x : Slow) (hx : ‖x.2‖ = r) : g x ≤ g z₀ := by
    obtain ⟨⟨a, b⟩, y⟩ := x
    have hp₁ : Periodic (fun a' ↦ g ((a', b), y)) 1 := fun a' ↦ by simpa using hper₁ ((a', b), y)
    obtain ⟨a', ha', hga⟩ := hp₁.exists_mem_Ico₀ one_pos a
    have hp₂ : Periodic (fun b' ↦ g ((a', b'), y)) 1 := fun b' ↦ by simpa using hper₂ ((a', b'), y)
    obtain ⟨b', hb', hgb⟩ := hp₂.exists_mem_Ico₀ one_pos b
    have he : g ((a, b), y) = g ((a', b'), y) := hga.trans hgb
    rw [he]
    exact hmax (show ((a', b'), y) ∈ K from
      ⟨⟨Ico_subset_Icc_self ha', Ico_subset_Icc_self hb'⟩, by simpa using hx⟩)
  have hB₀ : B z₀ < 0 := by
    have h := gradient_of_max hr hz₀r ((hg z₀ hz₀r).differentiableAt (by simp)) hglob
    have hgrad : outwardFoliationGradient rate g z₀ =
        (fderiv ℝ g z₀ (0, z₀.2) / (2 * r ^ 2)) • outwardFoliationGradient rate rad z₀ :=
      funext fun i ↦ DFunLike.congr_fun h _
    change tiltedPolarForm α δ rate base z₀ _ _ < 0
    rw [hgrad, tiltedPolarForm_smul_left]
    exact mul_neg_of_pos_of_neg (div_pos (hrad z₀ hz₀r) (by positivity)) (h₂ z₀ hz₀r)
  exact neg_of_sphere_continuous hr hB (fun x hx ↦ tiltedPolarForm_ne_zero (hadm x hx) (h₁ x hx)
    (h₂ x hx)) hz₀r hB₀ hz

end NLW

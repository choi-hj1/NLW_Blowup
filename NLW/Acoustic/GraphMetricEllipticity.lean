module

public import NLW.Acoustic.GraphTrialPotential

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Ellipticity of the graph spatial matrix

The spatial matrix measures the negative Lorentz square after projecting off the
graph time covector. Its normalized lower bound uses no quantitative timelike gap.
-/

public section

open scoped BigOperators RealInnerProductSpace

namespace NLW

local notation "ST" => ℝ × Space

private noncomputable def cartesianLorentzPair (p q : ST) : ℝ := p.1 * q.1 - ⟪p.2, q.2⟫

private theorem cartesianLorentzPair_comm (p q : ST) : cartesianLorentzPair p q = cartesianLorentzPair q p := by
  simp only [cartesianLorentzPair, mul_comm, real_inner_comm p.2 q.2]

private theorem cartesianLorentzPair_sum_left (p : Fin 3 → ST) (q : ST) :
    cartesianLorentzPair (∑ i, p i) q = ∑ i, cartesianLorentzPair (p i) q := by
  simp only [cartesianLorentzPair, Prod.fst_sum, Prod.snd_sum, Finset.sum_mul, sum_inner,
    Finset.sum_sub_distrib]

private theorem cartesianLorentzPair_sum_right (p : ST) (q : Fin 3 → ST) :
    cartesianLorentzPair p (∑ i, q i) = ∑ i, cartesianLorentzPair p (q i) := by
  simp only [cartesianLorentzPair, Prod.fst_sum, Prod.snd_sum, Finset.mul_sum, inner_sum,
    Finset.sum_sub_distrib]

private theorem cartesianLorentzPair_smul_left (c : ℝ) (p q : ST) :
    cartesianLorentzPair (c • p) q = c * cartesianLorentzPair p q := by
  simp only [cartesianLorentzPair, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_left]
  ring

private theorem cartesianLorentzPair_smul_right (c : ℝ) (p q : ST) :
    cartesianLorentzPair p (c • q) = c * cartesianLorentzPair p q := by
  rw [cartesianLorentzPair_comm, cartesianLorentzPair_smul_left, cartesianLorentzPair_comm q p]

private theorem cartesianLorentzPair_project (A P Q : ST) (hA : cartesianLorentzPair A A ≠ 0) :
    cartesianLorentzPair (P - (cartesianLorentzPair A P / cartesianLorentzPair A A) • A)
      (Q - (cartesianLorentzPair A Q / cartesianLorentzPair A A) • A) =
        cartesianLorentzPair P Q - cartesianLorentzPair A P * cartesianLorentzPair A Q / cartesianLorentzPair A A := by
  have subLeft (p q r : ST) :
      cartesianLorentzPair (p - q) r = cartesianLorentzPair p r - cartesianLorentzPair q r := by
    simp only [cartesianLorentzPair, Prod.fst_sub, Prod.snd_sub, inner_sub_left]
    ring
  have subRight (p q r : ST) :
      cartesianLorentzPair p (q - r) = cartesianLorentzPair p q - cartesianLorentzPair p r := by
    rw [cartesianLorentzPair_comm, subLeft, cartesianLorentzPair_comm q p,
      cartesianLorentzPair_comm r p]
  simp only [subLeft, subRight, cartesianLorentzPair_smul_left, cartesianLorentzPair_smul_right,
    cartesianLorentzPair_comm P A]
  field_simp [hA]
  ring

private theorem sum_coords_mul (p q : Space) :
    ∑ i : Fin 3, p i * q i = ⟪p, q⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, star_trivial, mul_comm]

/-- The drift product and the spatial principal block are symmetric in the spatial indices. -/
theorem graph_trial_spatial_matrix_symm (ψ : ST → ℝ) (z : ST) (i j : Fin 3) :
    graphTrialSpatialMatrix ψ i j z = graphTrialSpatialMatrix ψ j i z := by
  unfold graphTrialSpatialMatrix graphScalarSpatial
  rw [mul_comm, graph_principal_coefficient_comm ψ z i.succ j.succ]

/-- Project a graph spatial covector off the timelike graph time covector.
The Cartesian components `τ` and `ζ` are multiplied by the physical time scale
`exp (-(a + ψ (a, y)))`, which cancels from the mass-normalized Lorentz square.
They satisfy both Lorentz orthogonality and the inverse spatial component identity. -/
theorem graph_trial_spatial_quadratic_eq_projected_lorentz
    {ψ : ST → ℝ} {a : ℝ} {y : Space} (hψ : DifferentiableAt ℝ ψ (a, y))
    (hrad : 0 < physicalGraphRadicand ψ (a, y)) (hw : phaseGraphSlope 1 ψ (a, y) ≠ 0)
    (η : Space) :
    let g := gradient (fun u ↦ ψ (a, u)) y
    let v := 1 - ⟪g, y⟫
    let w := phaseGraphSlope 1 ψ (a, y)
    let D := v ^ 2 - ‖g‖ ^ 2
    let c := (v * ⟪y, η⟫ + ⟪g, η⟫) / D
    let τ := ⟪y, η⟫ - c * v
    let ζ := η + c • g
    (∑ i : Fin 3, ∑ j : Fin 3, graphTrialSpatialMatrix ψ i j (a, y) * (η i * η j)) =
      w ^ 2 * (‖ζ‖ ^ 2 - τ ^ 2) / D ∧
    v * τ + ⟪g, ζ⟫ = 0 ∧ η = ζ - (⟪y, ζ⟫ - τ) • g := by
  intro g v w D c τ ζ
  let z : ST := (a, y)
  let T := Real.exp (-(a + ψ z))
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let A : ST := (v, -g)
  let Y (i : Fin 3) : ST := (y i, e i)
  have hT : T ≠ 0 := Real.exp_ne_zero _
  have hw_ne : w ≠ 0 := hw
  have hD : 0 < D := hrad
  have hAA : cartesianLorentzPair A A = D := by
    simp only [cartesianLorentzPair, A, D, inner_neg_left, inner_neg_right, neg_neg,
      real_inner_self_eq_norm_sq, pow_two]
  have hAY (i : Fin 3) : cartesianLorentzPair A (Y i) = v * y i + g i := by
    simp only [cartesianLorentzPair, A, Y, e, inner_neg_left, EuclideanSpace.inner_basisFun_real, sub_neg_eq_add]
  have hgrad (u : Space) : fderiv ℝ ψ z (0, u) = ⟪g, u⟫ := by
    rw [show ⟪g, u⟫ = fderiv ℝ (fun r ↦ ψ (a, r)) y u from inner_gradient_left]
    exact (DFunLike.congr_fun
      (hψ.hasFDerivAt.comp y (hasFDerivAt_prodMk_right a y)).fderiv u).symm
  have ht : graphPhysicalVector ψ (1, 0) z = (v / (T * w), T⁻¹ • y) := by
    simp only [graphPhysicalVector, z, T, w, v, one_smul, zero_add, hgrad]
  have hx (k : Fin 3) : graphPhysicalVector ψ (0, EuclideanSpace.basisFun (Fin 3) ℝ k) z =
      (-g k / (T * w), T⁻¹ • e k) := by
    simp only [graphPhysicalVector, z, T, w, zero_smul, add_zero, hgrad, e,
      EuclideanSpace.inner_basisFun_real, zero_sub]
  have he (i j : Fin 3) : e i j = e j i := by
    rw [← EuclideanSpace.basisFun_inner (x := e i) (i := j),
      ← EuclideanSpace.basisFun_inner (x := e j) (i := i)]
    exact real_inner_comm (e i) (e j)
  have hm : physicalGraphMass ψ z ^ 2 = D / (T * w) ^ 2 := by
    unfold physicalGraphMass
    change (Real.exp (a + ψ z) * (Real.sqrt D / w)) ^ 2 = _
    simp only [mul_pow, div_pow, Real.sq_sqrt hD.le, T, Real.exp_neg, inv_pow]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  have h00 : graphPrincipalCoefficient ψ 0 0 z = D / (T * w) ^ 2 := by
    rw [graph_principal_coefficient_time_time_eq_mass_sq hψ hrad.le, hm]
  have h0 (i : Fin 3) : graphPrincipalCoefficient ψ i.succ 0 z =
      cartesianLorentzPair A (Y i) / (T ^ 2 * w) := by
    rw [graph_principal_coefficient_comm ψ z i.succ 0,
      graph_principal_coefficient_time_space, ht, hAY]
    simp only [hx, PiLp.smul_apply, smul_eq_mul]
    have hs (k : Fin 3) : -g k / (T * w) * (T⁻¹ * e k i) =
        (-1 / (T ^ 2 * w)) * (g k * e i k) := by
      rw [he k i]
      field_simp [hT, hw_ne]
    simp only [hs, ← Finset.mul_sum, sum_coords_mul, e, EuclideanSpace.inner_basisFun_real]
    field_simp
    ring
  have hsp (i j : Fin 3) : graphPrincipalCoefficient ψ i.succ j.succ z =
      cartesianLorentzPair (Y i) (Y j) / T ^ 2 := by
    rw [graph_principal_coefficient_space_space, ht]
    simp only [hx, PiLp.smul_apply, smul_eq_mul]
    have hs (k : Fin 3) : (T⁻¹ * e k i) * (T⁻¹ * e k j) =
        (T ^ 2)⁻¹ * (e i k * e j k) := by
      rw [he k i, he k j, ← inv_pow]
      ring
    simp only [hs, ← Finset.mul_sum, sum_coords_mul, cartesianLorentzPair, Y]
    field_simp
  let P (i : Fin 3) := Y i - (cartesianLorentzPair A (Y i) / D) • A
  have hentry (i j : Fin 3) : graphTrialSpatialMatrix ψ i j z =
      (-(w ^ 2 / D)) * cartesianLorentzPair (P i) (P j) := by
    have hp := cartesianLorentzPair_project A (Y i) (Y j) (ne_of_eq_of_ne hAA hD.ne')
    rw [hAA] at hp
    change _ = _ * cartesianLorentzPair _ _
    rw [show cartesianLorentzPair (P i) (P j) = _ from hp]
    unfold graphTrialSpatialMatrix graphTrialDrift graphScalarSpatial
    rw [h0, h0, hsp, ← graph_principal_coefficient_time_time_eq_mass_sq hψ hrad.le, h00]
    field_simp [hD.ne']
    ring
  have hsumY : (∑ i : Fin 3, η i • Y i) = ((⟪y, η⟫, η) : ST) := by
    apply Prod.ext
    · simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, Y, sum_coords_mul,
        real_inner_comm η y]
    · simpa only [Prod.snd_sum, Prod.smul_snd, Y, e, EuclideanSpace.basisFun_repr] using
        e.sum_repr η
  have hc : (∑ i : Fin 3, η i * (cartesianLorentzPair A (Y i) / D)) = c := by
    simp_rw [← mul_div_assoc, ← cartesianLorentzPair_smul_right]
    rw [← Finset.sum_div, ← cartesianLorentzPair_sum_right, hsumY]
    simp only [c, cartesianLorentzPair, A, inner_neg_left, sub_neg_eq_add]
  have hsumP : (∑ i : Fin 3, η i • P i) = ((τ, ζ) : ST) := by
    simp only [P, smul_sub, smul_smul, Finset.sum_sub_distrib]
    rw [← Finset.sum_smul, hc, hsumY]
    simp only [A, Prod.mk_sub_mk, Prod.smul_mk, smul_eq_mul, smul_neg, sub_neg_eq_add, τ, ζ]
  refine ⟨?_, ?_, ?_⟩
  · change (∑ i : Fin 3, ∑ j : Fin 3, graphTrialSpatialMatrix ψ i j z * (η i * η j)) = _
    conv_lhs =>
      enter [2, i, 2, j]
      rw [hentry]
      rw [show (-(w ^ 2 / D)) * cartesianLorentzPair (P i) (P j) * (η i * η j) =
          (-(w ^ 2 / D)) * cartesianLorentzPair (η i • P i) (η j • P j) by
        rw [cartesianLorentzPair_smul_left, cartesianLorentzPair_smul_right]
        ring]
    simp only [← Finset.mul_sum]
    have hsum : (∑ i : Fin 3, ∑ j : Fin 3,
        cartesianLorentzPair (η i • P i) (η j • P j)) = cartesianLorentzPair (τ, ζ) (τ, ζ) := by
      rw [← hsumP, cartesianLorentzPair_sum_left]
      simp only [cartesianLorentzPair_sum_right]
    rw [hsum]
    simp only [cartesianLorentzPair, real_inner_self_eq_norm_sq]
    ring
  · have hrel : c * (v ^ 2 - ‖g‖ ^ 2) = v * ⟪y, η⟫ + ⟪g, η⟫ :=
      (div_mul_cancel₀ _ hD.ne')
    simp only [τ, ζ, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    linear_combination -hrel
  · have hrel : ⟪y, ζ⟫ - τ = c := by
      simp only [ζ, τ, inner_add_right, real_inner_smul_right, v, real_inner_comm y g]
      ring
    rw [hrel]
    exact (add_sub_cancel_right η (c • g)).symm

private theorem projected_lorentz_lower_bound
    {y g η ζ : Space} {τ w wMin R G : ℝ}
    (hy : ‖y‖ ≤ R) (hg : ‖g‖ ≤ G) (hwMin : 0 < wMin) (hw : wMin ≤ w)
    (hD : 0 < (1 - ⟪g, y⟫) ^ 2 - ‖g‖ ^ 2)
    (hortho : (1 - ⟪g, y⟫) * τ + ⟪g, ζ⟫ = 0)
    (hinverse : η = ζ - (⟪y, ζ⟫ - τ) • g) :
    wMin ^ 2 / ((1 + R * G) ^ 2 * (1 + (R + 1) * G) ^ 2) * ‖η‖ ^ 2 ≤
      w ^ 2 * (‖ζ‖ ^ 2 - τ ^ 2) / ((1 - ⟪g, y⟫) ^ 2 - ‖g‖ ^ 2) := by
  let v := 1 - ⟪g, y⟫
  let D := v ^ 2 - ‖g‖ ^ 2
  let A := 1 + R * G
  let B := 1 + (R + 1) * G
  let L := ‖ζ‖ ^ 2 - τ ^ 2
  change 0 < D at hD
  change v * τ + ⟪g, ζ⟫ = 0 at hortho
  change wMin ^ 2 / (A ^ 2 * B ^ 2) * ‖η‖ ^ 2 ≤ w ^ 2 * L / D
  have hR := (norm_nonneg y).trans hy
  have hG := (norm_nonneg g).trans hg
  have hA : 0 < A := by dsimp only [A]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  have hvSq : 0 < v ^ 2 := by dsimp only [D] at hD; linarith [sq_nonneg ‖g‖]
  have hτprod : v ^ 2 * τ ^ 2 ≤ ‖g‖ ^ 2 * ‖ζ‖ ^ 2 := by
    have ht : v * τ = -⟪g, ζ⟫ := eq_neg_of_add_eq_zero_left hortho
    rw [← mul_pow, ← mul_pow, ht]
    have h := (sq_le_sq₀ (abs_nonneg ⟪g, ζ⟫) (mul_nonneg (norm_nonneg g) (norm_nonneg ζ))).2
      (abs_real_inner_le_norm g ζ)
    simpa only [sq_abs, neg_sq] using h
  have hL : 0 ≤ L := by
    have h := mul_le_mul_of_nonneg_right
      (show ‖g‖ ^ 2 ≤ v ^ 2 by dsimp only [D] at hD; linarith) (sq_nonneg ‖ζ‖)
    exact sub_nonneg.mpr (le_of_mul_le_mul_left (hτprod.trans h) hvSq)
  have hτ : |τ| ≤ ‖ζ‖ :=
    (sq_le_sq₀ (abs_nonneg τ) (norm_nonneg ζ)).mp (by simpa only [sq_abs] using sub_nonneg.mp hL)
  have hnorm : ‖η‖ ≤ B * ‖ζ‖ := by
    have hscalar : |⟪y, ζ⟫ - τ| ≤ (R + 1) * ‖ζ‖ := calc
      _ ≤ |⟪y, ζ⟫| + |τ| := abs_sub _ _
      _ ≤ R * ‖ζ‖ + ‖ζ‖ := add_le_add
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg ζ))) hτ
      _ = _ := by ring
    calc
      ‖η‖ ≤ ‖ζ‖ + |⟪y, ζ⟫ - τ| * ‖g‖ := by
        rw [hinverse]
        simpa only [norm_smul, Real.norm_eq_abs] using norm_sub_le ζ ((⟪y, ζ⟫ - τ) • g)
      _ ≤ ‖ζ‖ + ((R + 1) * ‖ζ‖) * G := add_le_add_right
        (mul_le_mul hscalar hg (norm_nonneg g) (le_trans (abs_nonneg _) hscalar)) _
      _ = B * ‖ζ‖ := by dsimp only [B]; ring
  have hv : |v| ≤ A := calc
    _ ≤ |(1 : ℝ)| + |⟪g, y⟫| := abs_sub _ _
    _ ≤ A := by
      rw [abs_one]
      exact add_le_add_right ((abs_real_inner_le_norm _ _).trans
        (by simpa only [mul_comm G R] using mul_le_mul hg hy (norm_nonneg y) hG)) 1
  have hDζ : D * ‖ζ‖ ^ 2 ≤ v ^ 2 * L := by
    dsimp only [D, L]
    linear_combination hτprod
  have hbound : D * ‖η‖ ^ 2 ≤ (A ^ 2 * B ^ 2) * L := calc
    _ ≤ D * (B * ‖ζ‖) ^ 2 := mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg η) (mul_nonneg hB.le (norm_nonneg ζ))).2 hnorm) hD.le
    _ = B ^ 2 * (D * ‖ζ‖ ^ 2) := by ring
    _ ≤ B ^ 2 * (v ^ 2 * L) := mul_le_mul_of_nonneg_left hDζ (sq_nonneg B)
    _ ≤ B ^ 2 * (A ^ 2 * L) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        (by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg v) hA.le).2 hv) hL) (sq_nonneg B)
    _ = _ := by ring
  rw [div_mul_eq_mul_div]
  apply (div_le_div_iff₀ (mul_pos (pow_pos hA _) (pow_pos hB _)) hD).2
  calc
    _ = wMin ^ 2 * (D * ‖η‖ ^ 2) := by ring
    _ ≤ wMin ^ 2 * ((A ^ 2 * B ^ 2) * L) := mul_le_mul_of_nonneg_left hbound (sq_nonneg wMin)
    _ ≤ w ^ 2 * ((A ^ 2 * B ^ 2) * L) := mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ hwMin.le (hwMin.le.trans hw)).2 hw) (by positivity)
    _ = _ := by ring

/-- The graph spatial quadratic form has an explicit ellipticity constant on a
bounded region with bounded graph gradient and positive slope. Strict timelikeness
is required pointwise, with no uniform lower bound on the radicand. -/
theorem graph_trial_spatial_matrix_elliptic
    {ψ : ST → ℝ} {a : ℝ} {y : Space} {R G wMin : ℝ}
    (hψ : DifferentiableAt ℝ ψ (a, y)) (hrad : 0 < physicalGraphRadicand ψ (a, y))
    (hy : ‖y‖ ≤ R) (hg : ‖gradient (fun u ↦ ψ (a, u)) y‖ ≤ G)
    (hwMin : 0 < wMin) (hw : wMin ≤ phaseGraphSlope 1 ψ (a, y)) (η : Fin 3 → ℝ) :
    wMin ^ 2 / ((1 + R * G) ^ 2 * (1 + (R + 1) * G) ^ 2) * (∑ i, η i ^ 2) ≤
      ∑ i, ∑ j, graphTrialSpatialMatrix ψ i j (a, y) * (η i * η j) := by
  let ηE : Space := WithLp.toLp 2 η
  have hη : (∑ i, η i ^ 2) = ‖ηE‖ ^ 2 := by
    simpa only [EuclideanSpace.inner_basisFun_real] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_sq_inner_left ηE
  obtain ⟨hform, hortho, hinverse⟩ := graph_trial_spatial_quadratic_eq_projected_lorentz
    hψ hrad (hwMin.trans_le hw).ne' ηE
  change _ ≤ ∑ i, ∑ j, graphTrialSpatialMatrix ψ i j (a, y) * (ηE i * ηE j)
  rw [hη, hform]
  exact projected_lorentz_lower_bound hy hg hwMin hw hrad hortho hinverse

/-- Supply the positive ellipticity constant and the symmetry and ellipticity
premises of the late graph join for a graph whose spatial gradient vanishes
outside the controlled ball. The exterior bound uses the same slope lower bound. -/
theorem graph_trial_spatial_matrix_late_tail_bounds
    {ψ : ST → ℝ} {a₀ R G wMin : ℝ} (hR : 0 ≤ R) (hG : 0 ≤ G) (hwMin : 0 < wMin)
    (hψ : ∀ s ∈ Set.Ioi a₀, ∀ y : Space, DifferentiableAt ℝ ψ (s, y))
    (hrad : ∀ s ∈ Set.Ioi a₀, ∀ y : Space, ‖y‖ ≤ R → 0 < physicalGraphRadicand ψ (s, y))
    (hg : ∀ s ∈ Set.Ioi a₀, ∀ y : Space, ‖y‖ ≤ R → ‖gradient (fun u ↦ ψ (s, u)) y‖ ≤ G)
    (hgOutside : ∀ s ∈ Set.Ioi a₀, ∀ y : Space, R < ‖y‖ →
      gradient (fun u ↦ ψ (s, u)) y = 0)
    (hw : ∀ s ∈ Set.Ioi a₀, ∀ y : Space, wMin ≤ phaseGraphSlope 1 ψ (s, y)) :
    let ell := wMin ^ 2 / ((1 + R * G) ^ 2 * (1 + (R + 1) * G) ^ 2)
    0 < ell ∧
      (∀ s y i j, graphTrialSpatialMatrix ψ i j (s, y) = graphTrialSpatialMatrix ψ j i (s, y)) ∧
      ∀ s ∈ Set.Ioi a₀, ∀ y (η : Fin 3 → ℝ),
        ell * (∑ i, η i ^ 2) ≤ ∑ i, ∑ j, graphTrialSpatialMatrix ψ i j (s, y) * (η i * η j) := by
  intro ell
  refine ⟨by dsimp only [ell]; positivity, fun s y ↦ graph_trial_spatial_matrix_symm ψ (s, y), ?_⟩
  intro s hs y η
  by_cases hy : ‖y‖ ≤ R
  · exact graph_trial_spatial_matrix_elliptic (hψ s hs y) (hrad s hs y hy) hy (hg s hs y hy)
      hwMin (hw s hs y) η
  · have hzero := hgOutside s hs y (lt_of_not_ge hy)
    have hradOut : 0 < physicalGraphRadicand ψ (s, y) := by
      simp [physicalGraphRadicand, hzero]
    have hout := graph_trial_spatial_matrix_elliptic (G := 0) (hψ s hs y)
      hradOut le_rfl (by rw [hzero, norm_zero]) hwMin (hw s hs y) η
    simp only [mul_zero, add_zero, one_pow, mul_one, div_one] at hout
    have hden : 1 ≤ (1 + R * G) ^ 2 * (1 + (R + 1) * G) ^ 2 := by
      have h₁ : 1 ≤ 1 + R * G := le_add_of_nonneg_right (mul_nonneg hR hG)
      have h₂ : 1 ≤ 1 + (R + 1) * G := le_add_of_nonneg_right (mul_nonneg (by positivity) hG)
      calc
        1 = (1 : ℝ) ^ 2 * 1 ^ 2 := by norm_num
        _ ≤ _ := mul_le_mul ((sq_le_sq₀ zero_le_one (zero_le_one.trans h₁)).2 h₁)
          ((sq_le_sq₀ zero_le_one (zero_le_one.trans h₂)).2 h₂) (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_right (div_le_self (sq_nonneg wMin) hden)
      (Finset.sum_nonneg fun i _ ↦ sq_nonneg (η i))).trans hout

end NLW

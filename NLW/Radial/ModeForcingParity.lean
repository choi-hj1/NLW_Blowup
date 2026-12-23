module

public import NLW.Angular.HeatPolynomial
public import NLW.Cauchy.Sphere

import NLW.Angular.SphericalGreen
import NLW.Cauchy.CompactIntegral
import NLW.Cauchy.Signed
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Center parity of projected radial forcing -/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff BigOperators

namespace NLW

/-- The degree-`l` Legendre coefficient of the angular forcing at signed radius `r`,
with the normalized spherical measure. -/
@[expose] noncomputable def projectedModeForcing (l : ℕ) (p : Space) (h : Space → ℝ)
    (r : ℝ) : ℝ :=
  ∫ η : UnitSphere, legendre l (inner ℝ p (η : Space)) * h (r • (η : Space)) ∂sphereProb

private theorem contDiff_legendre_kernel (l : ℕ) (p : Space) :
    ContDiff ℝ ∞ (fun x : Space => legendre l (inner ℝ p x)) :=
  (contDiff_legendre l).comp (innerSL ℝ p).contDiff

private theorem integrable_sphere_of_continuous {f : UnitSphere → ℝ}
    (hf : Continuous f) : Integrable f sphereProb := by
  let _ : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Applying the antipode gives the signed-radius parity of the Legendre coefficient. -/
theorem projectedModeForcing_neg (l : ℕ) (p : Space) {h : Space → ℝ}
    (hh : Continuous h) (r : ℝ) :
    projectedModeForcing l p h (-r) = (-1 : ℝ) ^ l * projectedModeForcing l p h r := by
  unfold projectedModeForcing
  let f (η : UnitSphere) := legendre l (inner ℝ p (η : Space)) * h ((-r) • (η : Space))
  have hf : Continuous f :=
    ((contDiff_legendre_kernel l p).continuous.comp continuous_subtypeVal).mul
      (hh.comp ((continuous_const_smul (-r)).comp continuous_subtypeVal))
  change (∫ η, f η ∂sphereProb) = _
  rw [← integral_sphere_antipode f hf, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  simp only [f, sphereMap, LinearIsometryEquiv.coe_neg, inner_neg_right, neg_smul, smul_neg,
    neg_neg, legendre_neg, mul_assoc]

private theorem iteratedDeriv_smul_line {h : Space → ℝ} (hh : ContDiff ℝ ∞ h)
    (j : ℕ) (x : Space) (t : ℝ) :
    iteratedDeriv j (fun s : ℝ => h (s • x)) t =
      iteratedFDeriv ℝ j h (t • x) (fun _ => x) := by
  let L : ℝ →L[ℝ] Space := ContinuousLinearMap.toSpanSingleton ℝ x
  change iteratedDeriv j (h ∘ L) t = _
  rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right hh t (by simp)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, L,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul]

/-- The ambient formula for the spherical Laplacian on a smooth function homogeneous
of degree `j`. In particular it applies to each homogeneous Taylor polynomial. -/
theorem sphericalLaplaceAt_of_homogeneous {j : ℕ} {h : Space → ℝ}
    (hh : ContDiff ℝ ∞ h) (hhom : ∀ (t : ℝ) x, h (t • x) = t ^ j * h x) (x : Space) :
    sphericalLaplaceAt h x = Laplacian.laplacian h x - (j : ℝ) * ((j : ℝ) + 1) * h x := by
  have hline : (fun t : ℝ => h (t • x)) = fun t => t ^ j * h x :=
    funext fun t => hhom t x
  have hfirst : deriv (fun t : ℝ => t ^ j * h x) = fun t => (j : ℝ) * t ^ (j - 1) * h x := by
    funext t
    rw [deriv_mul_const_field, deriv_pow_field]
  have hsecond : deriv (fun t : ℝ => (j : ℝ) * t ^ (j - 1) * h x) =
      fun t => (j : ℝ) * ((j - 1 : ℕ) : ℝ) * t ^ (j - 1 - 1) * h x := by
    funext t
    rw [deriv_mul_const_field, deriv_const_mul_field, deriv_pow_field]
    ring
  have h₁ := iteratedDeriv_smul_line hh 1 x 1
  have h₂ := iteratedDeriv_smul_line hh 2 x 1
  have hvec : (![x, x] : Fin 2 → Space) = fun _ => x := by
    ext i
    fin_cases i <;> rfl
  simp only [hline, iteratedDeriv_one, hfirst, one_pow, mul_one, one_smul, iteratedFDeriv_one_apply] at h₁
  rw [hline, show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, hfirst, hsecond] at h₂
  simp only [one_pow, mul_one, one_smul, ← hvec] at h₂
  change (j : ℝ) * ((j - 1 : ℕ) : ℝ) * h x = iteratedFDeriv ℝ 2 h x ![x, x] at h₂
  rw [iteratedFDeriv_two_apply h x ![x, x]] at h₂
  change _ = fderiv ℝ (fderiv ℝ h) x x x at h₂
  rw [sphericalLaplaceAt, ← h₁, ← h₂]
  cases j with
  | zero => simp
  | succ j => simp only [Nat.add_one_sub_one, Nat.cast_succ]; ring

private theorem contDiff_laplacian_mode {h : Space → ℝ} (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (Laplacian.laplacian h) := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis h e]
  exact ContDiff.sum fun i _ =>
    (ContinuousMultilinearMap.apply ℝ _ ℝ ![e i, e i]).contDiff.comp
      (hh.iteratedFDeriv_right (by simp))

private theorem pow_mul_laplacian_smul {j : ℕ} {h : Space → ℝ}
    (hh : ContDiff ℝ ∞ h) (hhom : ∀ (t : ℝ) x, h (t • x) = t ^ j * h x)
    (t : ℝ) (x : Space) :
    t ^ 2 * Laplacian.laplacian h (t • x) = t ^ j * Laplacian.laplacian h x := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have heq : (fun z => h (t • z)) = t ^ j • h := funext (hhom t)
  have hd := congrFun (iteratedFDeriv_comp_const_smul t
    (hh.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp))) x
  rw [heq, iteratedFDeriv_const_smul_apply (hh.contDiffAt.of_le (by simp))] at hd
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (fun A : Space [×2]→L[ℝ] ℝ => A ![e i, e i]) hd.symm

private theorem laplacian_homogeneous_add_two {j : ℕ} {h : Space → ℝ}
    (hh : ContDiff ℝ ∞ h) (hhom : ∀ (t : ℝ) x, h (t • x) = t ^ (j + 2) * h x)
    (t : ℝ) (x : Space) :
    Laplacian.laplacian h (t • x) = t ^ j * Laplacian.laplacian h x := by
  apply congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℝ))
    ((contDiff_laplacian_mode hh).continuous.comp (continuous_id.smul continuous_const))
    ((continuous_id.pow j).mul continuous_const) ?_) t
  intro s hs
  have hs' : s ≠ 0 := hs
  apply mul_left_cancel₀ (pow_ne_zero 2 hs')
  change s ^ 2 * Laplacian.laplacian h (s • x) = s ^ 2 * (s ^ j * Laplacian.laplacian h x)
  simpa only [pow_add, mul_assoc, mul_left_comm] using pow_mul_laplacian_smul hh hhom s x

private theorem laplacian_eq_zero_of_homogeneous_small {j : ℕ} {h : Space → ℝ}
    (hh : ContDiff ℝ ∞ h) (hhom : ∀ (t : ℝ) x, h (t • x) = t ^ j * h x)
    (hj : j < 2) (x : Space) : Laplacian.laplacian h x = 0 := by
  interval_cases j
  · simpa using (pow_mul_laplacian_smul hh hhom 0 x).symm
  · have heq : (fun t : ℝ => t * Laplacian.laplacian h (t • x)) =
        fun _ => Laplacian.laplacian h x := by
      apply Continuous.ext_on (dense_compl_singleton (0 : ℝ))
        (continuous_id.mul ((contDiff_laplacian_mode hh).continuous.comp
          (continuous_id.smul continuous_const))) continuous_const
      intro t ht
      apply mul_left_cancel₀ (show t ≠ 0 from ht)
      change t * (t * Laplacian.laplacian h (t • x)) = t * Laplacian.laplacian h x
      simpa only [pow_one, pow_two, mul_assoc] using pow_mul_laplacian_smul hh hhom t x
    simpa only [zero_mul] using (congrFun heq 0).symm

/-- A smooth homogeneous ambient term of degree below the projection degree has
zero Legendre coefficient on the unit sphere. -/
theorem projectedModeForcing_one_eq_zero_of_homogeneous {j l : ℕ} (hj : j < l)
    {p : Space} (hp : ‖p‖ = 1) {h : Space → ℝ} (hh : ContDiff ℝ ∞ h)
    (hhom : ∀ (t : ℝ) x, h (t • x) = t ^ j * h x) :
    projectedModeForcing l p h 1 = 0 := by
  induction j using Nat.strong_induction_on generalizing h with
  | ind j ih =>
    let K (x : Space) := legendre l (inner ℝ p x)
    have hK : ContDiff ℝ ∞ K := contDiff_legendre_kernel l p
    have hΔ := contDiff_laplacian_mode hh
    have hlap : (∫ y : UnitSphere, K y * Laplacian.laplacian h y ∂sphereProb) = 0 := by
      rcases j with _ | _ | j
      · simp only [laplacian_eq_zero_of_homogeneous_small hh hhom (by decide), mul_zero,
          integral_zero]
      · simp only [laplacian_eq_zero_of_homogeneous_small hh hhom (by decide), mul_zero,
          integral_zero]
      · simpa only [projectedModeForcing, one_smul, K] using
          ih j (by omega) (by omega) hΔ (laplacian_homogeneous_add_two hh hhom)
    have hP (y : UnitSphere) : sphereLaplacian (fun z : UnitSphere => h z) y =
        Laplacian.laplacian h y - (j : ℝ) * ((j : ℝ) + 1) * h y :=
      (sphereLaplacian_restrict hh y).trans (sphericalLaplaceAt_of_homogeneous hh hhom y)
    have hKlap (y : UnitSphere) : sphereLaplacian (fun z : UnitSphere => K z) y =
        -((l : ℝ) * ((l : ℝ) + 1)) * K y :=
      (sphereLaplacian_restrict hK y).trans (sphericalLaplaceAt_legendre l hp y)
    have hgreen := integral_mul_sphereLaplacian_comm hK hh
    simp only [hP, hKlap] at hgreen
    have hi : Integrable (fun y : UnitSphere => K y * h y) sphereProb :=
      integrable_sphere_of_continuous ((hK.mul hh).continuous.comp continuous_subtypeVal)
    have hiΔ : Integrable (fun y : UnitSphere => K y * Laplacian.laplacian h y) sphereProb :=
      integrable_sphere_of_continuous ((hK.mul hΔ).continuous.comp continuous_subtypeVal)
    let J : ℝ := (j : ℝ) * ((j : ℝ) + 1)
    let L : ℝ := (l : ℝ) * ((l : ℝ) + 1)
    change (∫ y : UnitSphere, K y * (Laplacian.laplacian h y - J * h y) ∂sphereProb) =
      ∫ y : UnitSphere, h y * (-L * K y) ∂sphereProb at hgreen
    simp_rw [mul_sub, show ∀ y : UnitSphere, K y * (J * h y) = J * (K y * h y) from
      fun y => by ring, show ∀ y : UnitSphere, h y * (-L * K y) = -L * (K y * h y) from
      fun y => by ring] at hgreen
    rw [integral_sub hiΔ (hi.const_mul J), integral_const_mul, integral_const_mul, hlap] at hgreen
    have hjl : J < L := by
      have hj' : (j : ℝ) < l := by exact_mod_cast hj
      have hj₀ : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
      dsimp only [J, L]
      exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hj' (by linarith) (by positivity) (by linarith)
    have hz : (L - J) * (∫ y : UnitSphere, K y * h y ∂sphereProb) = 0 := by linarith
    simpa only [projectedModeForcing, one_smul, K] using
      (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hjl.ne')

private theorem contDiff_apply_multilinear {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {j : ℕ} {A : E → Space [×j]→L[ℝ] ℝ}
    {v : E → Fin j → Space} (hA : ContDiff ℝ ∞ A) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun x => A x (v x)) :=
  (ContinuousMultilinearMap.analyticOnNhd_apply (s := univ)).contDiff.comp (hA.prodMk hv)

private noncomputable def modeTaylorRemainder (n : ℕ) (h : Space → ℝ) (z : ℝ × Space) : ℝ :=
  ∫ t in (0 : ℝ)..1, ((1 - t) ^ n / (Nat.factorial n : ℝ)) *
    iteratedFDeriv ℝ (n + 1) h ((t * z.1) • z.2) (fun _ => z.2)

private theorem contDiff_modeTaylorRemainder (n : ℕ) {h : Space → ℝ}
    (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (modeTaylorRemainder n h) := by
  have hD : ContDiff ℝ ∞ (iteratedFDeriv ℝ (n + 1) h) := hh.iteratedFDeriv_right (by simp)
  have hx : ContDiff ℝ ∞ (fun z : (ℝ × Space) × ℝ => (z.2 * z.1.1) • z.1.2) := by
    fun_prop
  have hv : ContDiff ℝ ∞ (fun z : (ℝ × Space) × ℝ => (fun _ : Fin (n + 1) => z.1.2)) :=
    contDiff_pi.mpr fun _ => contDiff_snd.comp contDiff_fst
  have hw : ContDiff ℝ ∞ (fun z : (ℝ × Space) × ℝ => (1 - z.2) ^ n / (Nat.factorial n : ℝ)) := by
    fun_prop
  have hf := hw.mul (contDiff_apply_multilinear (hD.comp hx) hv)
  rw [show modeTaylorRemainder n h =
    (fun z => ∫ t in Ioc (0 : ℝ) 1, ((1 - t) ^ n / (Nat.factorial n : ℝ)) *
      iteratedFDeriv ℝ (n + 1) h ((t * z.1) • z.2) (fun _ => z.2)) from
      funext fun z => intervalIntegral.integral_of_le zero_le_one]
  exact ContDiff.parametric_integral (μ := volume) isCompact_Icc Ioc_subset_Icc_self
    measure_Ioc_lt_top.ne hf

private theorem eq_taylor_sum_add_modeTaylorRemainder (n : ℕ) {h : Space → ℝ}
    (hh : ContDiff ℝ ∞ h) (r : ℝ) (x : Space) :
    h (r • x) = (∑ j ∈ Finset.range (n + 1), (Nat.factorial j : ℝ)⁻¹ *
      (r ^ j * iteratedFDeriv ℝ j h 0 (fun _ => x))) + r ^ (n + 1) * modeTaylorRemainder n h (r, x) := by
  let g (t : ℝ) := h (t • (r • x))
  have hg : ContDiff ℝ ∞ g := hh.comp (contDiff_id.smul contDiff_const)
  have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hderiv (j : ℕ) (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      iteratedDerivWithin j g (uIcc 0 1) t =
        r ^ j * iteratedFDeriv ℝ j h ((t * r) • x) (fun _ => x) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc zero_ne_one)
      (hg.contDiffAt.of_le (by simp)) ht, iteratedDeriv_smul_line hh, smul_smul]
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
      (iteratedFDeriv ℝ j h ((t * r) • x)).map_smul_univ (fun _ => r) (fun _ => x)
  have hTaylor := taylor_integral_remainder (f := g) (x := 1) (x₀ := 0) (n := n)
    ((hg.of_le (by simp)).contDiffOn)
  rw [taylor_within_apply] at hTaylor
  simp only [hderiv _ 0 (by rw [hI]; exact ⟨le_rfl, zero_le_one⟩), sub_zero, one_pow,
    mul_one, zero_mul, zero_smul, smul_eq_mul] at hTaylor
  have hrem :
      (∫ t in (0 : ℝ)..1, ((1 - t) ^ n / (Nat.factorial n : ℝ)) *
        iteratedDerivWithin (n + 1) g (uIcc 0 1) t) =
      r ^ (n + 1) * modeTaylorRemainder n h (r, x) := by
    rw [modeTaylorRemainder, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [hderiv _ t ht]
    ring
  rw [hrem] at hTaylor
  simp only [g, one_smul] at hTaylor
  linarith only [hTaylor]

/-- The projection of smooth ambient forcing is smooth in signed radius. -/
theorem contDiff_projectedModeForcing (l : ℕ) (p : Space) {h : Space → ℝ}
    (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (projectedModeForcing l p h) := by
  let _ : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  exact contDiff_compact_integral_image (μ := sphereProb) (F := fun r x =>
    legendre l (inner ℝ p x) * h (r • x)) continuous_subtypeVal
      (((contDiff_legendre_kernel l p).comp contDiff_snd).mul
        (hh.comp (contDiff_fst.smul contDiff_snd)))

/-- Taylor terms of degree below the projection degree cancel, leaving a smooth
even quotient by the signed radius to degree `l`. The factorization holds at zero as well. -/
theorem exists_even_projectedModeForcing_quotient (l : ℕ) {p : Space} (hp : ‖p‖ = 1)
    {h : Space → ℝ} (hh : ContDiff ℝ ∞ h) :
    ∃ h₁ : ℝ → ℝ, ContDiff ℝ ∞ h₁ ∧ Function.Even h₁ ∧
      ∀ r : ℝ, projectedModeForcing l p h r = r ^ l * h₁ r := by
  cases l with
  | zero =>
    refine ⟨projectedModeForcing 0 p h, contDiff_projectedModeForcing 0 p hh, ?_, ?_⟩
    · intro r
      simpa only [pow_zero, one_mul] using projectedModeForcing_neg 0 p hh.continuous r
    · intro r
      simp only [pow_zero, one_mul]
  | succ n =>
    let _ : CompactSpace UnitSphere :=
      isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
    let K (x : Space) := legendre (n + 1) (inner ℝ p x)
    have hK : ContDiff ℝ ∞ K := contDiff_legendre_kernel _ _
    let T (j : ℕ) (x : Space) := iteratedFDeriv ℝ j h 0 (fun _ => x)
    let h₁ (r : ℝ) := ∫ η : UnitSphere, K η * modeTaylorRemainder n h (r, η) ∂sphereProb
    have hT (j : ℕ) : ContDiff ℝ ∞ (T j) :=
      contDiff_apply_multilinear contDiff_const (contDiff_pi.mpr fun _ => contDiff_id)
    have hThom (j : ℕ) (r : ℝ) (x : Space) : T j (r • x) = r ^ j * T j x := by
      simpa only [T, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
        (iteratedFDeriv ℝ j h 0).map_smul_univ (fun _ => r) (fun _ => x)
    have hrem := contDiff_modeTaylorRemainder n hh
    have h₁smooth : ContDiff ℝ ∞ h₁ :=
      contDiff_compact_integral_image (μ := sphereProb) (F := fun r x =>
        K x * modeTaylorRemainder n h (r, x)) continuous_subtypeVal
          ((hK.comp contDiff_snd).mul hrem)
    have hfactor (r : ℝ) : projectedModeForcing (n + 1) p h r = r ^ (n + 1) * h₁ r := by
      let U (j : ℕ) (x : Space) := ((Nat.factorial j : ℝ)⁻¹ * r ^ j) * (K x * T j x)
      have hU (j : ℕ) : Integrable (fun η : UnitSphere => U j η) sphereProb :=
        integrable_sphere_of_continuous
          ((contDiff_const.mul (hK.mul (hT j))).continuous.comp continuous_subtypeVal)
      have hV : Integrable (fun η : UnitSphere => K η * modeTaylorRemainder n h (r, η))
          sphereProb :=
        integrable_sphere_of_continuous
          ((hK.mul (hrem.comp (contDiff_const.prodMk contDiff_id))).continuous.comp
            continuous_subtypeVal)
      have hsplit (η : UnitSphere) :
          K η * h (r • (η : Space)) = (∑ j ∈ Finset.range (n + 1), U j η) +
            r ^ (n + 1) * (K η * modeTaylorRemainder n h (r, η)) := by
        rw [eq_taylor_sum_add_modeTaylorRemainder n hh, mul_add, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun j _ => by dsimp only [U, T]; ring
        · ring
      unfold projectedModeForcing
      rw [integral_congr_ae (Eventually.of_forall hsplit),
        integral_add (integrable_finsetSum _ fun j _ => hU j) (hV.const_mul _),
        integral_finsetSum _ (fun j _ => hU j), integral_const_mul]
      change _ + r ^ (n + 1) * h₁ r = _
      suffices (∑ j ∈ Finset.range (n + 1), ∫ η : UnitSphere, U j η ∂sphereProb) = 0 by
        rw [this, zero_add]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hz := projectedModeForcing_one_eq_zero_of_homogeneous (Finset.mem_range.mp hj)
        hp (hT j) (hThom j)
      simp only [projectedModeForcing, one_smul] at hz
      simp only [U, integral_const_mul, show (∫ η : UnitSphere, K η * T j η ∂sphereProb) = 0
        from hz, mul_zero]
    refine ⟨h₁, h₁smooth, ?_, hfactor⟩
    have he : (fun r : ℝ => h₁ (-r)) = h₁ := by
      apply Continuous.ext_on (dense_compl_singleton (0 : ℝ))
        (h₁smooth.continuous.comp continuous_neg) h₁smooth.continuous
      intro r hr
      have hr' : r ≠ 0 := hr
      have hn : (-r) ^ (n + 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hr')
      apply mul_left_cancel₀ hn
      calc
        _ = projectedModeForcing (n + 1) p h (-r) := (hfactor (-r)).symm
        _ = (-1 : ℝ) ^ (n + 1) * projectedModeForcing (n + 1) p h r :=
          projectedModeForcing_neg _ _ hh.continuous _
        _ = _ := by rw [hfactor, ← mul_assoc, ← mul_pow, neg_one_mul]
    exact congrFun he

/-- Ambient smoothness on an open ball suffices for the factorization on each
strictly smaller closed interval of signed radii. -/
theorem exists_even_projectedModeForcing_quotient_on_Icc (l : ℕ) {p : Space} (hp : ‖p‖ = 1)
    {R S : ℝ} (hR : 0 < R) (hRS : R < S) {h : Space → ℝ}
    (hh : ContDiffOn ℝ ∞ h (Metric.ball 0 S)) :
    ∃ h₁ : ℝ → ℝ, ContDiff ℝ ∞ h₁ ∧ Function.Even h₁ ∧
      ∀ r ∈ Icc (-R) R, projectedModeForcing l p h r = r ^ l * h₁ r := by
  let b : ContDiffBump (0 : Space) :=
    ⟨R, (R + S) / 2, hR, by linarith⟩
  have hbS : b.rOut < S := by change (R + S) / 2 < S; linarith
  let g (x : Space) := b x * h x
  have hg : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.mpr fun x => by
    by_cases hx : x ∈ Metric.ball (0 : Space) S
    · exact b.contDiffAt.mul (hh.contDiffAt (Metric.isOpen_ball.mem_nhds hx))
    · have hx' : x ∈ (Metric.closedBall (0 : Space) b.rOut)ᶜ :=
        fun hmem => hx (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hmem).trans_lt hbS))
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx'] with y hy
      have hy' : b.rOut ≤ dist y 0 :=
        le_of_lt (lt_of_not_ge (fun hle => hy (Metric.mem_closedBall.mpr hle)))
      simp only [g, b.zero_of_le_dist hy', zero_mul]
  obtain ⟨h₁, hs, he, hf⟩ := exists_even_projectedModeForcing_quotient l hp hg
  refine ⟨h₁, hs, he, fun r hr => ?_⟩
  rw [← hf r]
  unfold projectedModeForcing
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  have hη : ‖(η : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp η.property
  have hmem : r • (η : Space) ∈ Metric.closedBall (0 : Space) b.rIn := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hη, mul_one, Real.norm_eq_abs]
    exact abs_le.mpr hr
  simp only [g, b.one_of_mem_closedBall hmem, one_mul]

end NLW

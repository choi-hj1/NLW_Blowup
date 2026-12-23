module

public import NLW.Radial.ModeForcingParity
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import all NLW.Radial.ModeForcingParity
import NLW.Angular.SphericalGreen
import NLW.Cauchy.CompactIntegral
import NLW.Cauchy.Signed
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Signed-radius coefficients of homogeneous harmonics

Spherical Green's identity cancels all lower homogeneous Taylor terms. The
integral Taylor remainder gives a regular even quotient and its derivative bounds.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff BigOperators Topology

namespace NLW

/-- The coefficient against an ambient solid harmonic restricted to the unit sphere. -/
@[expose] noncomputable def harmonicModeForcing (P h : Space → ℝ) (r : ℝ) : ℝ :=
  ∫ η : UnitSphere, P η * h (r • (η : Space)) ∂sphereProb

/-- A degree-`l` solid harmonic is orthogonal to every smooth homogeneous ambient
term of degree `j < l`, in particular to every homogeneous polynomial of that degree. -/
theorem integral_mul_homogeneous_eq_zero_of_harmonic {j l : ℕ} (hj : j < l)
    {P h : Space → ℝ} (hP : ContDiff ℝ ∞ P)
    (hPhom : ∀ (t : ℝ) x, P (t • x) = t ^ l * P x)
    (hPlap : ∀ x, Laplacian.laplacian P x = 0) (hh : ContDiff ℝ ∞ h)
    (hhom : ∀ (t : ℝ) x, h (t • x) = t ^ j * h x) :
    (∫ y : UnitSphere, P y * h y ∂sphereProb) = 0 := by
  induction j using Nat.strong_induction_on generalizing h with
  | ind j ih =>
    have hΔ := contDiff_laplacian_mode hh
    have hlap : (∫ y : UnitSphere, P y * Laplacian.laplacian h y ∂sphereProb) = 0 := by
      rcases j with _ | _ | j
      · simp only [laplacian_eq_zero_of_homogeneous_small hh hhom (by decide), mul_zero,
          integral_zero]
      · simp only [laplacian_eq_zero_of_homogeneous_small hh hhom (by decide), mul_zero,
          integral_zero]
      · exact ih j (by omega) (by omega) hΔ (laplacian_homogeneous_add_two hh hhom)
    let J : ℝ := (j : ℝ) * ((j : ℝ) + 1)
    let L : ℝ := (l : ℝ) * ((l : ℝ) + 1)
    have hhlap (y : UnitSphere) : sphereLaplacian (fun z : UnitSphere => h z) y =
        Laplacian.laplacian h y - J * h y :=
      (sphereLaplacian_restrict hh y).trans (sphericalLaplaceAt_of_homogeneous hh hhom y)
    have hPlap' (y : UnitSphere) : sphereLaplacian (fun z : UnitSphere => P z) y =
        -L * P y := by
      rw [sphereLaplacian_restrict hP, sphericalLaplaceAt_of_homogeneous hP hPhom,
        hPlap, zero_sub, neg_mul]
    have hgreen := integral_mul_sphereLaplacian_comm hP hh
    simp only [hhlap, hPlap'] at hgreen
    have hi : Integrable (fun y : UnitSphere => P y * h y) sphereProb :=
      integrable_sphere_of_continuous ((hP.mul hh).continuous.comp continuous_subtypeVal)
    have hiΔ : Integrable (fun y : UnitSphere => P y * Laplacian.laplacian h y) sphereProb :=
      integrable_sphere_of_continuous ((hP.mul hΔ).continuous.comp continuous_subtypeVal)
    simp_rw [mul_sub, show ∀ y : UnitSphere, P y * (J * h y) = J * (P y * h y) from
      fun y => by ring, show ∀ y : UnitSphere, h y * (-L * P y) = -L * (P y * h y) from
      fun y => by ring] at hgreen
    rw [integral_sub hiΔ (hi.const_mul J), integral_const_mul, integral_const_mul, hlap] at hgreen
    have hjl : J < L := by
      have hj' : (j : ℝ) < l := by exact_mod_cast hj
      have hj₀ : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
      dsimp only [J, L]
      exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hj' (by linarith) (by positivity) (by linarith)
    have hz : (L - J) * (∫ y : UnitSphere, P y * h y ∂sphereProb) = 0 := by linarith
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hjl.ne')

/-- Signed-radius parity follows from homogeneity and invariance under the antipode. -/
theorem harmonicModeForcing_neg {l : ℕ} {P h : Space → ℝ}
    (hP : Continuous P) (hh : Continuous h)
    (hPhom : ∀ (t : ℝ) x, P (t • x) = t ^ l * P x) (r : ℝ) :
    harmonicModeForcing P h (-r) = (-1 : ℝ) ^ l * harmonicModeForcing P h r := by
  let f (η : UnitSphere) := P η * h ((-r) • (η : Space))
  have hf : Continuous f := (hP.comp continuous_subtypeVal).mul
    (hh.comp ((continuous_const_smul (-r)).comp continuous_subtypeVal))
  change (∫ η, f η ∂sphereProb) = _
  rw [← integral_sphere_antipode f hf, harmonicModeForcing, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  simp only [f, sphereMap, LinearIsometryEquiv.coe_neg, neg_smul, smul_neg, neg_neg]
  rw [← neg_one_smul ℝ (η : Space), hPhom, mul_assoc]

/-- The signed-radius coefficient is smooth for smooth ambient factors. -/
theorem contDiff_harmonicModeForcing {P h : Space → ℝ}
    (hP : ContDiff ℝ ∞ P) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (harmonicModeForcing P h) := by
  let _ : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  exact contDiff_compact_integral_image (μ := sphereProb)
    (F := fun r x => P x * h (r • x)) continuous_subtypeVal
    ((hP.comp contDiff_snd).mul (hh.comp (contDiff_fst.smul contDiff_snd)))

private theorem iteratedDeriv_compact_integral_mode {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
    {μ : Measure K} [IsFiniteMeasure μ] {F : ℝ → K → ℝ}
    (hF : ∀ j : ℕ, Continuous (fun z : ℝ × K => iteratedDeriv j (F · z.2) z.1))
    (hline : ∀ k, ContDiff ℝ ∞ (F · k)) (j : ℕ) :
    iteratedDeriv j (fun r => ∫ k, F r k ∂μ) =
      fun r => ∫ k, iteratedDeriv j (F · k) r ∂μ := by
  induction j with
  | zero => simp only [iteratedDeriv_zero]
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext r
    exact (hasDerivAt_compact_integral (μ := μ)
      (F := fun s k => iteratedDeriv j (F · k) s)
      (F' := fun s k => iteratedDeriv (j + 1) (F · k) s) (hF j) (hF (j + 1))
      (fun s k => by
        rw [iteratedDeriv_succ]
        exact ((hline k).differentiable_iteratedDeriv j (by simp) s).hasDerivAt) r).deriv

/-- Differentiation of a coefficient in the signed radius integrates the ambient
directional derivative of the same order against the original harmonic. -/
theorem iteratedDeriv_harmonicModeForcing {P h : Space → ℝ} (hP : Continuous P)
    (hh : ContDiff ℝ ∞ h) (j : ℕ) (r : ℝ) :
    iteratedDeriv j (harmonicModeForcing P h) r =
      ∫ η : UnitSphere, P η * iteratedFDeriv ℝ j h (r • (η : Space)) (fun _ => (η : Space))
        ∂sphereProb := by
  let _ : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  let F (s : ℝ) (η : UnitSphere) := P η * h (s • (η : Space))
  have hder (k : ℕ) (s : ℝ) (η : UnitSphere) :
      iteratedDeriv k (F · η) s =
        P η * iteratedFDeriv ℝ k h (s • (η : Space)) (fun _ => (η : Space)) := by
    rw [show (F · η) = (P η * (fun t : ℝ => h (t • (η : Space))) ·) from rfl,
      iteratedDeriv_const_mul_field, iteratedDeriv_smul_line hh]
  have hjoint (k : ℕ) : Continuous
      (fun z : ℝ × UnitSphere => iteratedDeriv k (F · z.2) z.1) := by
    simp only [hder]
    have hv : Continuous (fun z : ℝ × UnitSphere => (fun _ : Fin k => (z.2 : Space))) :=
      continuous_pi fun _ => continuous_subtypeVal.comp continuous_snd
    exact (hP.comp (continuous_subtypeVal.comp continuous_snd)).mul
      (continuous_eval.comp
        (((hh.continuous_iteratedFDeriv (by simp)).comp
          (continuous_fst.smul (continuous_subtypeVal.comp continuous_snd))).prodMk hv))
  have hline (η : UnitSphere) : ContDiff ℝ ∞ (F · η) :=
    contDiff_const.mul (hh.comp (contDiff_id.smul contDiff_const))
  change iteratedDeriv j (fun s => ∫ η, F s η ∂sphereProb) r = _
  rw [congrFun (iteratedDeriv_compact_integral_mode hjoint hline j) r]
  simp only [hder]

/-- All radial Taylor coefficients below the harmonic degree vanish at the center. -/
theorem iteratedDeriv_harmonicModeForcing_zero {j l : ℕ} (hj : j < l)
    {P h : Space → ℝ} (hP : ContDiff ℝ ∞ P)
    (hPhom : ∀ (t : ℝ) x, P (t • x) = t ^ l * P x)
    (hPlap : ∀ x, Laplacian.laplacian P x = 0) (hh : ContDiff ℝ ∞ h) :
    iteratedDeriv j (harmonicModeForcing P h) 0 = 0 := by
  let T (x : Space) := iteratedFDeriv ℝ j h 0 (fun _ => x)
  have hT : ContDiff ℝ ∞ T :=
    contDiff_apply_multilinear contDiff_const (contDiff_pi.mpr fun _ => contDiff_id)
  have hThom (t : ℝ) (x : Space) : T (t • x) = t ^ j * T x := by
    simpa only [T, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
      (iteratedFDeriv ℝ j h 0).map_smul_univ (fun _ => t) (fun _ => x)
  rw [iteratedDeriv_harmonicModeForcing hP.continuous hh]
  simp only [zero_smul]
  exact integral_mul_homogeneous_eq_zero_of_harmonic hj hP hPhom hPlap hT hThom

private theorem iteratedDeriv_iteratedDeriv_mode (a b : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv b (iteratedDeriv a f) = iteratedDeriv (a + b) f := by
  simp only [iteratedDeriv_eq_iterate, Nat.add_comm a b, Function.iterate_add_apply]

private theorem contDiff_iteratedDeriv_mode {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv a f) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro b _
  rw [iteratedDeriv_iteratedDeriv_mode]
  exact hf.differentiable_iteratedDeriv (a + b) (by
    simpa only [Nat.cast_add] using (show (↑(a + b) : ℕ∞ω) < ∞ from by
      exact WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _)))

private noncomputable def radialTaylorQuotient (n : ℕ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ((1 - t) ^ n / (Nat.factorial n : ℝ)) * iteratedDeriv (n + 1) f (t * r)

private theorem iteratedDeriv_radialTaylorQuotient (n : ℕ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (j : ℕ) (r : ℝ) :
    iteratedDeriv j (radialTaylorQuotient n f) r =
      ∫ t in (0 : ℝ)..1, ((1 - t) ^ n / (Nat.factorial n : ℝ)) *
        (t ^ j * iteratedDeriv (n + 1 + j) f (t * r)) := by
  let K := Icc (0 : ℝ) 1
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let μ : Measure K := volume.comap Subtype.val
  let _ : IsFiniteMeasure μ := ⟨by
    rw [show μ = volume.comap Subtype.val from rfl,
      (MeasurableEmbedding.subtypeVal measurableSet_Icc).comap_apply, image_univ,
      Subtype.range_coe]
    exact isCompact_Icc.measure_lt_top⟩
  let F (s : ℝ) (t : K) := ((1 - (t : ℝ)) ^ n / (Nat.factorial n : ℝ)) *
    iteratedDeriv (n + 1) f ((t : ℝ) * s)
  have hD : ContDiff ℝ ∞ (iteratedDeriv (n + 1) f) := contDiff_iteratedDeriv_mode hf _
  have heq (k : ℕ) (s : ℝ) (t : K) :
      iteratedDeriv k (F · t) s = ((1 - (t : ℝ)) ^ n / (Nat.factorial n : ℝ)) *
        ((t : ℝ) ^ k * iteratedDeriv (n + 1 + k) f ((t : ℝ) * s)) := by
    have hcomp := congrFun (iteratedDeriv_comp_const_mul
      (hD.of_le (show (k : ℕ∞ω) ≤ ∞ by simp)) (t : ℝ)) s
    change iteratedDeriv k (_ * (fun x => iteratedDeriv (n + 1) f ((t : ℝ) * x)) ·) s = _
    rw [iteratedDeriv_const_mul_field, hcomp, iteratedDeriv_iteratedDeriv_mode]
  have hcont (k : ℕ) : Continuous
      (fun z : ℝ × K => iteratedDeriv k (F · z.2) z.1) := by
    simp only [heq]
    have ht : Continuous (fun z : ℝ × K => (z.2 : ℝ)) := continuous_subtypeVal.comp continuous_snd
    exact ((continuous_const.sub ht).pow n |>.div_const _).mul
      ((ht.pow k).mul ((hf.continuous_iteratedDeriv _ (by simp)).comp (ht.mul continuous_fst)))
  have hline (t : K) : ContDiff ℝ ∞ (F · t) :=
    contDiff_const.mul (hD.comp (contDiff_const.mul contDiff_id))
  have hsub (G : ℝ → ℝ) : (∫ t : K, G t ∂μ) = ∫ t in (0 : ℝ)..1, G t := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact (integral_subtype_comap measurableSet_Icc G).trans integral_Icc_eq_integral_Ioc
  have hq : radialTaylorQuotient n f = fun s => ∫ t : K, F s t ∂μ := by
    funext s
    exact (hsub _).symm
  rw [hq, congrFun (iteratedDeriv_compact_integral_mode (μ := μ) hcont hline j) r]
  simp only [heq]
  exact hsub (fun t => ((1 - t) ^ n / (Nat.factorial n : ℝ)) *
    (t ^ j * iteratedDeriv (n + 1 + j) f (t * r)))

private theorem contDiff_radialTaylorQuotient (n : ℕ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (radialTaylorQuotient n f) := by
  have hD := contDiff_iteratedDeriv_mode hf (n + 1)
  have hg : ContDiff ℝ ∞ (fun z : ℝ × ℝ =>
      ((1 - z.2) ^ n / (Nat.factorial n : ℝ)) * iteratedDeriv (n + 1) f (z.2 * z.1)) :=
    (((contDiff_const.sub contDiff_snd).pow n).div_const _).mul
      (hD.comp (contDiff_snd.mul contDiff_fst))
  rw [show radialTaylorQuotient n f = (fun r => ∫ t in Ioc (0 : ℝ) 1,
    ((1 - t) ^ n / (Nat.factorial n : ℝ)) * iteratedDeriv (n + 1) f (t * r)) from
    funext fun _ => intervalIntegral.integral_of_le zero_le_one]
  exact hg.parametric_integral isCompact_Icc Ioc_subset_Icc_self measure_Ioc_lt_top.ne

private theorem pow_mul_radialTaylorQuotient (n : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hz : ∀ j ≤ n, iteratedDeriv j f 0 = 0) (r : ℝ) :
    f r = r ^ (n + 1) * radialTaylorQuotient n f r := by
  let g (t : ℝ) := f (r * t)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_const.mul contDiff_id)
  have hderiv (j : ℕ) (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      iteratedDerivWithin j g (uIcc 0 1) t = r ^ j * iteratedDeriv j f (r * t) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc zero_ne_one)
      (hg.contDiffAt.of_le (by simp)) ht]
    exact congrFun (iteratedDeriv_comp_const_mul (hf.of_le (by simp)) r) t
  have htaylor := taylor_integral_remainder (f := g) (x := 1) (x₀ := 0) (n := n)
    ((hg.of_le (by simp)).contDiffOn)
  have hpoly : taylorWithinEval g n (uIcc (0 : ℝ) 1) 0 1 = 0 := by
    rw [taylor_within_apply]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [hderiv j 0 (by simp), mul_zero,
      hz j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), mul_zero, smul_zero]
  rw [hpoly, sub_zero] at htaylor
  calc
    f r = _ := by simpa only [g, mul_one] using htaylor
    _ = r ^ (n + 1) * radialTaylorQuotient n f r := by
      rw [radialTaylorQuotient, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [hderiv _ t ht, mul_comm r t, smul_eq_mul]
      ring

/-- An order-`j` ambient derivative bound on the ball controls the order-`j`
radial derivative of the coefficient, with the spherical `L¹` norm of the weight. -/
theorem norm_iteratedDeriv_harmonicModeForcing_le {P h : Space → ℝ} (hP : Continuous P)
    (hh : ContDiff ℝ ∞ h) {j : ℕ} {r R M : ℝ} (hr : |r| ≤ R)
    (hM : ∀ x ∈ Metric.closedBall (0 : Space) R, ‖iteratedFDeriv ℝ j h x‖ ≤ M) :
    ‖iteratedDeriv j (harmonicModeForcing P h) r‖ ≤
      (∫ η : UnitSphere, ‖P η‖ ∂sphereProb) * M := by
  rw [iteratedDeriv_harmonicModeForcing hP hh, ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (Eventually.of_forall fun η => ?_))
  · exact (integrable_sphere_of_continuous (hP.comp continuous_subtypeVal)).norm.mul_const M
  · have hη : ‖(η : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp η.property
    have hmem : r • (η : Space) ∈ Metric.closedBall (0 : Space) R := by
      rwa [Metric.mem_closedBall, dist_zero_right, norm_smul, hη, mul_one, Real.norm_eq_abs]
    dsimp only
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hbound := (iteratedFDeriv ℝ j h (r • (η : Space))).le_opNorm (fun _ => (η : Space))
    simp only [hη, Finset.prod_const_one, mul_one] at hbound
    exact hbound.trans (hM _ hmem)

private theorem norm_iteratedDeriv_radialTaylorQuotient_le (n : ℕ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) {j : ℕ} {r R B : ℝ} (hB : 0 ≤ B) (hr : |r| ≤ R)
    (hbound : ∀ s, |s| ≤ R → ‖iteratedDeriv (n + 1 + j) f s‖ ≤ B) :
    ‖iteratedDeriv j (radialTaylorQuotient n f) r‖ ≤ B / (Nat.factorial n : ℝ) := by
  rw [iteratedDeriv_radialTaylorQuotient n hf]
  have hfac : 0 < (Nat.factorial n : ℝ) := by positivity
  have hpoint (t : ℝ) (ht : t ∈ uIoc (0 : ℝ) 1) :
      ‖((1 - t) ^ n / (Nat.factorial n : ℝ)) *
        (t ^ j * iteratedDeriv (n + 1 + j) f (t * r))‖ ≤ B / (Nat.factorial n : ℝ) := by
    rw [uIoc_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)] at ht
    obtain ⟨ht₀, ht₁⟩ := ht
    have hs : |t * r| ≤ R := by
      rw [abs_mul, abs_of_nonneg ht₀.le]
      exact (mul_le_of_le_one_left (abs_nonneg r) ht₁).trans hr
    have hw : (1 - t) ^ n ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr ht₁) (sub_le_self _ ht₀.le)
    have htj : t ^ j ≤ 1 := pow_le_one₀ ht₀.le ht₁
    rw [norm_mul, norm_mul, Real.norm_eq_abs ((1 - t) ^ n / _),
      Real.norm_eq_abs (t ^ j), abs_of_nonneg (div_nonneg (by positivity) hfac.le),
      abs_of_nonneg (pow_nonneg ht₀.le _)]
    have hinner : t ^ j * ‖iteratedDeriv (n + 1 + j) f (t * r)‖ ≤ B :=
      (mul_le_mul_of_nonneg_left (hbound _ hs) (pow_nonneg ht₀.le _)).trans
        (mul_le_of_le_one_left hB htj)
    calc
      _ ≤ (1 / (Nat.factorial n : ℝ)) * B :=
        mul_le_mul (div_le_div_of_nonneg_right hw hfac.le) hinner (by positivity) (by positivity)
      _ = _ := by ring
  simpa only [sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const hpoint

/-- The coefficient of a degree-`l` solid harmonic factors globally on signed radii
as `r ^ l * q r`, with `q` smooth and even. Its order-`j` derivative on a closed
radius interval is bounded by an order-`l+j` ambient derivative bound on the
corresponding ball and the spherical `L¹` norm of the harmonic. -/
theorem exists_even_harmonicModeForcing_quotient (l : ℕ) {P h : Space → ℝ}
    (hP : ContDiff ℝ ∞ P) (hPhom : ∀ (t : ℝ) x, P (t • x) = t ^ l * P x)
    (hPlap : ∀ x, Laplacian.laplacian P x = 0) (hh : ContDiff ℝ ∞ h) :
    ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧ Function.Even q ∧
      (∀ r, harmonicModeForcing P h r = r ^ l * q r) ∧
      ∀ (j : ℕ) {r R M : ℝ}, |r| ≤ R → 0 ≤ M →
        (∀ x ∈ Metric.closedBall (0 : Space) R, ‖iteratedFDeriv ℝ (l + j) h x‖ ≤ M) →
        ‖iteratedDeriv j q r‖ ≤
          ((∫ η : UnitSphere, ‖P η‖ ∂sphereProb) * M) / (Nat.factorial (l - 1) : ℝ) := by
  let f := harmonicModeForcing P h
  have hf := contDiff_harmonicModeForcing hP hh
  have hnorm : 0 ≤ (∫ η : UnitSphere, ‖P η‖ ∂sphereProb) :=
    integral_nonneg fun _ => norm_nonneg _
  suffices ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧
      (∀ r, f r = r ^ l * q r) ∧
      ∀ (j : ℕ) {r R M : ℝ}, |r| ≤ R → 0 ≤ M →
        (∀ x ∈ Metric.closedBall (0 : Space) R, ‖iteratedFDeriv ℝ (l + j) h x‖ ≤ M) →
        ‖iteratedDeriv j q r‖ ≤
          ((∫ η : UnitSphere, ‖P η‖ ∂sphereProb) * M) / (Nat.factorial (l - 1) : ℝ) by
    obtain ⟨q, hq, hfactor, hbound⟩ := this
    refine ⟨q, hq, ?_, hfactor, hbound⟩
    have he : (fun r : ℝ => q (-r)) = q := by
      apply Continuous.ext_on (dense_compl_singleton (0 : ℝ))
        (hq.continuous.comp continuous_neg) hq.continuous
      intro r hr
      apply mul_left_cancel₀ (pow_ne_zero l (neg_ne_zero.mpr (show r ≠ 0 from hr)))
      calc
        (-r) ^ l * q (-r) = f (-r) := (hfactor (-r)).symm
        _ = (-1 : ℝ) ^ l * f r := harmonicModeForcing_neg hP.continuous hh.continuous hPhom r
        _ = (-r) ^ l * q r := by rw [hfactor, ← mul_assoc, ← mul_pow, neg_one_mul]
    exact congrFun he
  cases l with
  | zero =>
      refine ⟨f, hf, fun r => by simp only [pow_zero, one_mul], ?_⟩
      intro j r R M hr _ hM
      simpa only [Nat.zero_add, Nat.zero_sub, Nat.factorial_zero, Nat.cast_one, div_one] using
        norm_iteratedDeriv_harmonicModeForcing_le hP.continuous hh hr hM
  | succ n =>
      have hz (j : ℕ) (hj : j ≤ n) : iteratedDeriv j f 0 = 0 :=
        iteratedDeriv_harmonicModeForcing_zero (Nat.lt_succ_of_le hj) hP hPhom hPlap hh
      refine ⟨radialTaylorQuotient n f, contDiff_radialTaylorQuotient n hf,
        pow_mul_radialTaylorQuotient n hf hz, ?_⟩
      intro j r R M hr hM₀ hM
      simpa only [Nat.succ_sub_one] using norm_iteratedDeriv_radialTaylorQuotient_le n hf
        (j := j) (mul_nonneg hnorm hM₀) hr fun s hs =>
          norm_iteratedDeriv_harmonicModeForcing_le hP.continuous hh hs hM

/-- Local smoothness of the ambient forcing suffices on every strictly smaller
closed radius interval. The derivative bound uses the original ambient forcing
on that same ball, including at the endpoints. -/
theorem exists_even_harmonicModeForcing_quotient_on_Icc (l : ℕ) {P h : Space → ℝ}
    (hP : ContDiff ℝ ∞ P) (hPhom : ∀ (t : ℝ) x, P (t • x) = t ^ l * P x)
    (hPlap : ∀ x, Laplacian.laplacian P x = 0)
    {R S : ℝ} (hR : 0 ≤ R) (hRS : R < S)
    (hh : ContDiffOn ℝ ∞ h (Metric.ball 0 S)) :
    ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧ Function.Even q ∧
      (∀ r ∈ Icc (-R) R, harmonicModeForcing P h r = r ^ l * q r) ∧
      ∀ (j : ℕ) {r M : ℝ}, r ∈ Icc (-R) R → 0 ≤ M →
        (∀ x ∈ Metric.closedBall (0 : Space) R, ‖iteratedFDeriv ℝ (l + j) h x‖ ≤ M) →
        ‖iteratedDeriv j q r‖ ≤
          ((∫ η : UnitSphere, ‖P η‖ ∂sphereProb) * M) / (Nat.factorial (l - 1) : ℝ) := by
  let b : ContDiffBump (0 : Space) :=
    ⟨(R + S) / 2, (R + 3 * S) / 4, by linarith, by linarith⟩
  have hbS : b.rOut < S := by change (R + 3 * S) / 4 < S; linarith
  have hRb : R < b.rIn := by change R < (R + S) / 2; linarith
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
  have hnear (x : Space) (hx : x ∈ Metric.closedBall (0 : Space) R) :
      g =ᶠ[𝓝 x] h := by
    have hx' : x ∈ Metric.ball (0 : Space) b.rIn :=
      Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt hRb)
    filter_upwards [Metric.isOpen_ball.mem_nhds hx'] with y hy
    simp only [g, b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_mul]
  obtain ⟨q, hq, he, hfactor, hbound⟩ := exists_even_harmonicModeForcing_quotient l hP hPhom hPlap hg
  refine ⟨q, hq, he, ?_, ?_⟩
  · intro r hr
    rw [← hfactor r]
    unfold harmonicModeForcing
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    have hη : ‖(η : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp η.property
    have hmem : r • (η : Space) ∈ Metric.closedBall (0 : Space) R := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hη, mul_one, Real.norm_eq_abs]
      exact abs_le.mpr hr
    exact congrArg (P η * ·) (hnear _ hmem).eq_of_nhds.symm
  · intro j r M hr hM₀ hM
    refine hbound j (abs_le.mpr hr) hM₀ fun x hx => ?_
    rw [((hnear x hx).iteratedFDeriv ℝ (l + j)).eq_of_nhds]
    exact hM x hx

end NLW

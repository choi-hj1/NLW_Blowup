module

public import NLW.Radial.JoinedHighOrderCloseModel
public import NLW.Angular.RoundDiskSobolev
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import all NLW.Radial.JoinedHighOrderCloseModel
import NLW.Angular.RoundSlowTameMass
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The local Sobolev bound on unit arc balls of a large sphere

Proposition 5.8, (5.43). On the sphere of radius `J ≥ 4` the square of the value of a smooth
function at a point is bounded by the square integrals of its derivatives of order at most two over
the ball of radius one centered at the point, for the physical area. The derivatives are the three
rotation fields divided by `J`. The constant is numerical.
-/

public section

open MeasureTheory Set Finset
open scoped ContDiff ENNReal NNReal

namespace NLW

/-- The scaled rotation field in the plane of the coordinates `k` and `k + 1`. -/
@[expose] noncomputable def sphereLetter (J : ℝ) (k : Fin 3) (g : Space → ℝ) : Space → ℝ :=
  scaledRotationDeriv J (joinedRotation k) g

theorem contDiff_sphereLetter (J : ℝ) (k : Fin 3) {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (sphereLetter J k g) :=
  contDiff_scaledRotationDeriv J _ hg

/-- The sum of the squares of the derivatives of order at most two along the
scaled rotations. -/
@[expose] noncomputable def sphereDensity (J : ℝ) (g : Space → ℝ) (x : Space) : ℝ :=
  g x ^ 2 + ∑ k, sphereLetter J k g x ^ 2 + ∑ k, ∑ n, sphereLetter J k (sphereLetter J n g) x ^ 2

theorem sphereDensity_nonneg (J : ℝ) (g : Space → ℝ) (x : Space) : 0 ≤ sphereDensity J g x := by
  unfold sphereDensity
  positivity

theorem continuous_sphereDensity (J : ℝ) {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) :
    Continuous (sphereDensity J g) := by
  refine ((hg.continuous.pow 2).add (continuous_finsetSum _ fun k _ =>
    (contDiff_sphereLetter J k hg).continuous.pow 2)).add (continuous_finsetSum _ fun k _ =>
      continuous_finsetSum _ fun n _ =>
        (contDiff_sphereLetter J k (contDiff_sphereLetter J n hg)).continuous.pow 2)

private theorem rotation_apply (k : Fin 3) (x : Space) :
    joinedRotation k x = x k • EuclideanSpace.basisFun (Fin 3) ℝ (k + 1) -
      x (k + 1) • EuclideanSpace.basisFun (Fin 3) ℝ k := rfl

private theorem sphereLetter_eq (J : ℝ) (k : Fin 3) (g : Space → ℝ) (x : Space) :
    sphereLetter J k g x = scaledAngularWord J [(k, k + 1)] g x := by
  simp only [sphereLetter, scaledRotationDeriv, scaledAngularWord, angularDerivative,
    rotation_apply, map_smul, smul_eq_mul]

private theorem word_antisymm (J : ℝ) (i j : Fin 3) (g : Space → ℝ) (x : Space) :
    scaledAngularWord J [(i, j)] g x = -scaledAngularWord J [(j, i)] g x := by
  simp only [scaledAngularWord, angularDerivative, map_sub]
  ring

/-- The rotations of a local square are combinations of the three letters with
bounded coefficients. -/
private theorem exists_transported_expansion (p : UnitSphere) (E : Space ≃ₗᵢ[ℝ] Space) (i : Bool) :
    ∃ a : Fin 3 → ℝ, (∀ k, |a k| ≤ 2) ∧ ∀ (J : ℝ) (g : Space → ℝ),
      scaledRotationDeriv J (transportedRoundDiskRotation p E i) g =
        fun x => ∑ k, a k * sphereLetter J k g x := by
  obtain ⟨c, hc, h⟩ := exists_transportedRoundDiskRotation_coordinate_expansion p E i
  refine ⟨fun k => c (k, k + 1) - c (k + 1, k), fun k => ?_, fun J g => ?_⟩
  · have h₁ := hc (k, k + 1)
    have h₂ := hc (k + 1, k)
    rw [Real.norm_eq_abs] at h₁ h₂
    have h₃ := abs_sub (c (k, k + 1)) (c (k + 1, k))
    linarith
  · rw [h]
    funext x
    have hd (k : Fin 3) : scaledAngularWord J [(k, k)] g x = 0 := by
      have := word_antisymm J k k g x
      linarith
    simp only [sphereLetter_eq, Fintype.sum_prod_type, Fin.sum_univ_three, hd]
    have h₁ := word_antisymm J 1 0 g x
    have h₂ := word_antisymm J 2 1 g x
    have h₃ := word_antisymm J 0 2 g x
    simp only [Fin.isValue, zero_add, Fin.reduceAdd] at h₁ h₂ h₃ ⊢
    rw [h₁, h₂, h₃]
    ring

private theorem sphereLetter_sum (J : ℝ) (k : Fin 3) (b : Fin 3 → ℝ) {f : Fin 3 → Space → ℝ}
    (hf : ∀ n, ContDiff ℝ ∞ (f n)) (x : Space) :
    sphereLetter J k (fun x => ∑ n, b n * f n x) x = ∑ n, b n * sphereLetter J k (f n) x := by
  have hd (n : Fin 3) : HasFDerivAt (fun x => b n * f n x) (b n • fderiv ℝ (f n) x) x :=
    ((hf n).differentiable (by simp) x).hasFDerivAt.const_mul (b n)
  have h := (HasFDerivAt.fun_sum (u := (univ : Finset (Fin 3))) fun n _ => hd n).fderiv
  unfold sphereLetter scaledRotationDeriv
  rw [h]
  simp only [map_smul, smul_eq_mul, _root_.sum_apply, _root_.smul_apply, mul_sum]
  exact sum_congr rfl fun n _ => by ring

private theorem abs_le_of_sq_le {a D : ℝ} (h : a ^ 2 ≤ D) : |a| ≤ √D :=
  Real.abs_le_sqrt h

private theorem abs_letters_le (J : ℝ) (g : Space → ℝ) (x : Space) :
    |g x| ≤ √(sphereDensity J g x) ∧ (∀ k, |sphereLetter J k g x| ≤ √(sphereDensity J g x)) ∧
      ∀ k n, |sphereLetter J k (sphereLetter J n g) x| ≤ √(sphereDensity J g x) := by
  have h₁ : 0 ≤ ∑ k, sphereLetter J k g x ^ 2 := by positivity
  have h₂ : 0 ≤ ∑ k, ∑ n, sphereLetter J k (sphereLetter J n g) x ^ 2 := by positivity
  have h₀ := sq_nonneg (g x)
  refine ⟨abs_le_of_sq_le ?_, fun k => abs_le_of_sq_le ?_, fun k n => abs_le_of_sq_le ?_⟩
  · unfold sphereDensity
    linarith
  · have h₃ := single_le_sum (f := fun k => sphereLetter J k g x ^ 2)
      (fun k _ => sq_nonneg _) (mem_univ k)
    unfold sphereDensity
    linarith
  · have h₃ := single_le_sum (f := fun n => sphereLetter J k (sphereLetter J n g) x ^ 2)
      (fun k _ => sq_nonneg _) (mem_univ n)
    have h₄ := single_le_sum (f := fun k => ∑ n, sphereLetter J k (sphereLetter J n g) x ^ 2)
      (fun k _ => sum_nonneg fun n _ => sq_nonneg _) (mem_univ k)
    unfold sphereDensity
    linarith

private theorem abs_sum_le {a f : Fin 3 → ℝ} {R : ℝ} (ha : ∀ k, |a k| ≤ 2) (hf : ∀ k, |f k| ≤ R) :
    |∑ k, a k * f k| ≤ 6 * R := by
  have hR : 0 ≤ R := (abs_nonneg _).trans (hf 0)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => (?_ : _ ≤ 2 * R)).trans ?_)
  · rw [abs_mul]
    exact mul_le_mul (ha k) (hf k) (abs_nonneg _) (by norm_num)
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith

private theorem scaledRotationDeriv_smul (J c : ℝ) (A : Space →L[ℝ] Space) {f : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) : scaledRotationDeriv J A (fun x => f (c • x)) =
      fun x => scaledRotationDeriv J A f (c • x) := by
  funext x
  have h₁ : HasFDerivAt (fun y : Space => c • y) (c • ContinuousLinearMap.id ℝ Space) x :=
    (hasFDerivAt_id x).const_smul c
  have h := (((hf.differentiable (by simp)) (c • x)).hasFDerivAt.comp x h₁).fderiv
  change fderiv ℝ (f ∘ fun y => c • y) x (J⁻¹ • A x) = _
  rw [h, scaledRotationDeriv]
  have h₂ : (c • ContinuousLinearMap.id ℝ Space) (J⁻¹ • A x) = J⁻¹ • A (c • x) := by
    rw [map_smul A, smul_comm]
    rfl
  rw [ContinuousLinearMap.comp_apply, h₂]

private instance smallProductSphere_isFiniteMeasure (J : ℝ) :
    IsFiniteMeasure (physicalSphereArea J) := by
  unfold physicalSphereArea
  exact ⟨by
    rw [_root_.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

/-- Proposition 5.8, (5.43): the local Sobolev bound on the unit arc balls of the sphere of radius
`J ≥ 4`, uniform in `J` and in the center. -/
theorem enorm_sq_le_sphere_arcBall {J : ℝ} (hJ : 4 ≤ J) {g : Space → ℝ} (hg : ContDiff ℝ ∞ g)
    (w : UnitSphere) :
    ‖g w‖ₑ ^ (2 : ℝ) ≤ (5476 : ℝ≥0) * ∫⁻ v in {v : UnitSphere | J * sphericalArc v w < 1},
      ENNReal.ofReal (sphereDensity J g v) ∂physicalSphereArea J := by
  have hJ₀ : 0 < J := by linarith
  set f : Space → ℝ := fun x => g (J⁻¹ • x) with hf
  have hfs : ContDiff ℝ ∞ f := hg.comp (contDiff_const_smul _)
  have hw : J * sphericalArc w w < 1 := by
    have hn : ‖(w : Space)‖ = 1 := mem_sphere_zero_iff_norm.1 w.2
    rw [sphericalArc, real_inner_self_eq_norm_sq, hn, one_pow, Real.arccos_one, mul_zero]
    exact one_pos
  obtain ⟨E, _, hb⟩ := norm_le_physicalArcBall_sobolev one_pos (by linarith) w w hw hfs
  obtain ⟨a, ha, hA⟩ := exists_transported_expansion w E false
  obtain ⟨b, hb', hB⟩ := exists_transported_expansion w E true
  set B : Set UnitSphere := {v | J * sphericalArc v w < 1} with hBdef
  set I : ℝ := ∫ v in B, sphereDensity J g (v : Space) ∂physicalSphereArea J with hI
  have hDc : Continuous fun v : UnitSphere => sphereDensity J g (v : Space) :=
    (continuous_sphereDensity J hg).comp continuous_subtypeVal
  have hDi : Integrable (fun v : UnitSphere => sphereDensity J g (v : Space))
      ((physicalSphereArea J).restrict B) :=
    (hDc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).restrict
  have hI₀ : 0 ≤ I := integral_nonneg fun v => sphereDensity_nonneg J g _
  -- the norm of a function bounded by the density
  have hN {h : UnitSphere → ℝ} {c : ℝ} (hc : 0 ≤ c)
      (hh : ∀ v : UnitSphere, |h v| ≤ c * √(sphereDensity J g (v : Space))) :
      localSquareNorm (physicalSphereArea J) B h ≤ c * √I := by
    rw [localSquareNorm]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hI₀, hI, ← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun v => sq_nonneg _)
      (hDi.const_mul _) (Filter.Eventually.of_forall fun v => ?_)
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) (hh v) 2
    rw [mul_pow, Real.sq_sqrt (sphereDensity_nonneg J g _)] at h₁
    simpa only [Real.norm_eq_abs] using h₁
  have hunit (v : UnitSphere) : J⁻¹ • J • (v : Space) = v := by
    rw [smul_smul, inv_mul_cancel₀ hJ₀.ne', one_smul]
  have h₀ (v : UnitSphere) : |f (J • (v : Space))| ≤ 1 * √(sphereDensity J g (v : Space)) := by
    rw [hf, one_mul]
    simp only [hunit]
    exact (abs_letters_le J g v).1
  have h₁ {R : Space →L[ℝ] Space} {a : Fin 3 → ℝ} (ha : ∀ k, |a k| ≤ 2)
      (hR : ∀ (J : ℝ) (g : Space → ℝ), scaledRotationDeriv J R g =
        fun x => ∑ k, a k * sphereLetter J k g x) (v : UnitSphere) :
      |scaledRotationDeriv J R f (J • (v : Space))| ≤ 6 * √(sphereDensity J g (v : Space)) := by
    rw [hf, scaledRotationDeriv_smul J J⁻¹ R hg, hR]
    simp only [hunit]
    exact abs_sum_le ha (abs_letters_le J g v).2.1
  have h₂ (v : UnitSphere) :
      |scaledRotationDeriv J (transportedRoundDiskRotation w E false)
        (scaledRotationDeriv J (transportedRoundDiskRotation w E true) f) (J • (v : Space))| ≤
        36 * √(sphereDensity J g (v : Space)) := by
    rw [hf, scaledRotationDeriv_smul J J⁻¹ _ hg,
      scaledRotationDeriv_smul J J⁻¹ _ (contDiff_scaledRotationDeriv J _ hg), hB, hA]
    simp only [hunit]
    refine (abs_sum_le (R := 6 * √(sphereDensity J g (v : Space))) ha fun k => ?_).trans (by linarith)
    rw [sphereLetter_sum J k b fun n => contDiff_sphereLetter J n hg]
    exact abs_sum_le hb' ((abs_letters_le J g v).2.2 k)
  dsimp only at hb
  have hfw : f (J • (w : Space)) = g w := by
    rw [hf]
    simp only [hunit]
  rw [hfw, Real.norm_eq_abs, div_one, one_mul] at hb
  have hfin : |g w| ≤ 74 * √I := by
    have n₀ := hN one_pos.le h₀
    have n₁ := hN (by norm_num) (h₁ ha hA)
    have n₂ := hN (by norm_num) (h₁ hb' hB)
    have n₃ := hN (by norm_num) h₂
    linarith
  have hsq : g w ^ 2 ≤ 5476 * I := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hfin 2
    rw [sq_abs, mul_pow, Real.sq_sqrt hI₀] at h
    linarith
  calc
    _ = ENNReal.ofReal (g w ^ 2) := by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        Real.rpow_two, Real.norm_eq_abs, sq_abs]
    _ ≤ ENNReal.ofReal (5476 * I) := ENNReal.ofReal_le_ofReal hsq
    _ = _ := by
      rw [ENNReal.ofReal_mul (by norm_num), hI, ofReal_integral_eq_lintegral_ofReal hDi
        (Filter.Eventually.of_forall fun v => sphereDensity_nonneg J g _)]
      congr 1
      norm_num

end NLW

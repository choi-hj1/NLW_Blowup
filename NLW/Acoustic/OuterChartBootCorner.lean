module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import NLW.Angular.RoundDiskSobolev
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A planar pointwise estimate at the corner of a parallelogram

Section 4.4, after (4.26): local embedding near the boundary of a disk. There a coordinate square
need not fit inside it, so the estimate is stated for a parallelogram with one corner at the
evaluation point; no extension across the boundary is used.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped Topology

/-- Continuous partial derivatives give the derivative along every line. -/
theorem hasDerivAt_line_of_partials {g g₁ g₂ : ℝ × ℝ → ℝ} (h₁ : Continuous g₁)
    (h₂ : Continuous g₂) (d₁ : ∀ y : ℝ × ℝ, HasDerivAt (fun r ↦ g (r, y.2)) (g₁ y) y.1)
    (d₂ : ∀ y : ℝ × ℝ, HasDerivAt (fun r ↦ g (y.1, r)) (g₂ y) y.2) (y n : ℝ × ℝ) (a : ℝ) :
    HasDerivAt (fun r : ℝ ↦ g (y + r • n))
      (n.1 * g₁ (y + a • n) + n.2 * g₂ (y + a • n)) a := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.toSpanSingletonCLE.toContinuousLinearMap
  have hF := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := y + a • n) (f := fun p q ↦ g (p, q))
    (f₁ := fun p q ↦ ContinuousLinearMap.toSpanSingleton ℝ (g₁ (p, q)))
    (f₂ := fun p q ↦ ContinuousLinearMap.toSpanSingleton ℝ (g₂ (p, q)))
    (Filter.Eventually.of_forall fun v ↦ (d₁ v).hasFDerivAt)
    (Filter.Eventually.of_forall fun v ↦ (d₂ v).hasFDerivAt)
    (L.continuous.comp h₁).continuousAt (L.continuous.comp h₂).continuousAt
  have hl : HasDerivAt (fun r : ℝ ↦ y + r • n) n a := by
    simpa only [one_smul] using ((hasDerivAt_id' a).smul_const n).const_add y
  have h := hF.hasFDerivAt.comp_hasDerivAt a hl
  refine h.congr_deriv ?_
  simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, Function.HasUncurry.uncurry, id]

/-- The parallelogram with a corner at `y`. -/
@[expose] def cornerMap (y n₁ n₂ z : ℝ × ℝ) : ℝ × ℝ := y + z.1 • n₁ + z.2 • n₂

theorem continuous_cornerMap (y n₁ n₂ : ℝ × ℝ) : Continuous (cornerMap y n₁ n₂) := by
  unfold cornerMap
  fun_prop

private noncomputable def cornerLinear (n₁ n₂ : ℝ × ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
  Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) !![n₁.1, n₂.1; n₁.2, n₂.2]

private theorem cornerLinear_apply (n₁ n₂ z : ℝ × ℝ) :
    cornerLinear n₁ n₂ z = z.1 • n₁ + z.2 • n₂ := by
  rw [cornerLinear, Matrix.toLin_finTwoProd_apply]
  ext <;> simp [mul_comm]

private theorem det_cornerLinear (n₁ n₂ : ℝ × ℝ) :
    LinearMap.det (cornerLinear n₁ n₂) = n₁.1 * n₂.2 - n₂.1 * n₁.2 := by
  rw [cornerLinear, LinearMap.det_toLin, Matrix.det_fin_two_of]

/-- A parallelogram spanned by vectors with determinant of modulus one is
parametrized by the square without a Jacobian factor. -/
theorem setIntegral_corner_le {y n₁ n₂ : ℝ × ℝ} (hdet : |n₁.1 * n₂.2 - n₂.1 * n₁.2| = 1)
    {Q P : Set (ℝ × ℝ)} (hP : MeasurableSet P)
    (hsub : ∀ z ∈ Q, cornerMap y n₁ n₂ z ∈ P) {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (hf₀ : ∀ z, 0 ≤ f z) (hi : IntegrableOn f P) :
    (∫ z in Q, f (cornerMap y n₁ n₂ z)) ≤ ∫ z in P, f z := by
  have hdet' : LinearMap.det (cornerLinear n₁ n₂) ≠ 0 := by
    rw [det_cornerLinear]
    intro h
    rw [h, abs_zero] at hdet
    exact zero_ne_one hdet
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hL : MeasurePreserving (cornerLinear n₁ n₂) (volume : Measure (ℝ × ℝ)) volume := by
    refine ⟨(LinearMap.continuous_of_finiteDimensional _).measurable, ?_⟩
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet', det_cornerLinear, abs_inv, hdet,
      inv_one, ENNReal.ofReal_one, one_smul]
  have hψ : MeasurePreserving (cornerMap y n₁ n₂) (volume : Measure (ℝ × ℝ)) volume := by
    have h := (measurePreserving_add_left (volume : Measure (ℝ × ℝ)) y).comp hL
    have e : (y + ·) ∘ cornerLinear n₁ n₂ = cornerMap y n₁ n₂ := by
      funext z
      simp only [Function.comp_apply, cornerLinear_apply, cornerMap, add_assoc]
    rwa [e] at h
  have hr := hψ.restrict_preimage hP
  have hmap : (∫ z in P, f z) = ∫ z in cornerMap y n₁ n₂ ⁻¹' P, f (cornerMap y n₁ n₂ z) := by
    rw [← hr.map_eq]
    exact integral_map hr.measurable.aemeasurable hf.aestronglyMeasurable
  rw [hmap]
  refine setIntegral_mono_set ?_ (ae_of_all _ fun z ↦ hf₀ _)
    (Filter.Eventually.of_forall fun z hz ↦ hsub z hz)
  exact (hr.integrable_comp hf.aestronglyMeasurable).mpr hi

/-- A bound for the value at a corner by the square integrals of the function
and of its derivatives through order two, over any set containing the
parallelogram of side one half. -/
theorem sq_le_corner {y n₁ n₂ : ℝ × ℝ} (hdet : |n₁.1 * n₂.2 - n₂.1 * n₁.2| = 1)
    (h₁ : |n₁.1| ≤ 1 ∧ |n₁.2| ≤ 1) (h₂ : |n₂.1| ≤ 1 ∧ |n₂.2| ≤ 1)
    {P : Set (ℝ × ℝ)} (hP : MeasurableSet P)
    (hsub : ∀ z ∈ Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) (1 / 2), cornerMap y n₁ n₂ z ∈ P)
    {g : ℝ × ℝ → ℝ} {d : Fin 2 → ℝ × ℝ → ℝ} {e : Fin 2 → Fin 2 → ℝ × ℝ → ℝ}
    (hg : Continuous g) (hd : ∀ i, Continuous (d i)) (he : ∀ i k, Continuous (e i k))
    (g₁ : ∀ y : ℝ × ℝ, HasDerivAt (fun r ↦ g (r, y.2)) (d 0 y) y.1)
    (g₂ : ∀ y : ℝ × ℝ, HasDerivAt (fun r ↦ g (y.1, r)) (d 1 y) y.2)
    (d₁ : ∀ i, ∀ y : ℝ × ℝ, HasDerivAt (fun r ↦ d i (r, y.2)) (e 0 i y) y.1)
    (d₂ : ∀ i, ∀ y : ℝ × ℝ, HasDerivAt (fun r ↦ d i (y.1, r)) (e 1 i y) y.2)
    {A : ℝ} (ig : IntegrableOn (fun z ↦ g z ^ 2) P) (id : ∀ i, IntegrableOn (fun z ↦ d i z ^ 2) P)
    (ie : ∀ i k, IntegrableOn (fun z ↦ e i k z ^ 2) P) (bg : (∫ z in P, g z ^ 2) ≤ A)
    (bd : ∀ i, (∫ z in P, d i z ^ 2) ≤ A) (be : ∀ i k, (∫ z in P, e i k z ^ 2) ≤ A) :
    g y ^ 2 ≤ 64 * A := by
  let Q : Set (ℝ × ℝ) := Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) (1 / 2)
  let ψ := cornerMap y n₁ n₂
  have hψ : Continuous ψ := continuous_cornerMap y n₁ n₂
  have hQ : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
  have hA : 0 ≤ A := (integral_nonneg fun _ ↦ sq_nonneg _).trans bg
  have line₁ (z : ℝ × ℝ) (r : ℝ) : ψ (r, z.2) = (y + z.2 • n₂) + r • n₁ := by
    simp only [ψ, cornerMap]
    abel
  have line₂ (z : ℝ × ℝ) (r : ℝ) : ψ (z.1, r) = (y + z.1 • n₁) + r • n₂ := rfl
  have eg (z : ℝ × ℝ) : HasDerivAt (fun r ↦ g (ψ (r, z.2)))
      (n₁.1 * d 0 (ψ z) + n₁.2 * d 1 (ψ z)) z.1 := by
    have h := hasDerivAt_line_of_partials (hd 0) (hd 1) g₁ g₂ (y + z.2 • n₂) n₁ z.1
    simp only [← line₁] at h
    exact h
  have eg' (z : ℝ × ℝ) : HasDerivAt (fun r ↦ g (ψ (z.1, r)))
      (n₂.1 * d 0 (ψ z) + n₂.2 * d 1 (ψ z)) z.2 :=
    hasDerivAt_line_of_partials (hd 0) (hd 1) g₁ g₂ (y + z.1 • n₁) n₂ z.2
  have ed (i : Fin 2) (z : ℝ × ℝ) : HasDerivAt (fun r ↦ d i (ψ (r, z.2)))
      (n₁.1 * e 0 i (ψ z) + n₁.2 * e 1 i (ψ z)) z.1 := by
    have h := hasDerivAt_line_of_partials (he 0 i) (he 1 i) (d₁ i) (d₂ i) (y + z.2 • n₂) n₁ z.1
    simp only [← line₁] at h
    exact h
  have hcg : Continuous fun z ↦ g (ψ z) := hg.comp hψ
  have hcd (i : Fin 2) : Continuous fun z ↦ d i (ψ z) := (hd i).comp hψ
  have hce (i k : Fin 2) : Continuous fun z ↦ e i k (ψ z) := (he i k).comp hψ
  have h := norm_le_square_sobolev (F := ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
    (x := 0) (y := 0) (by norm_num) (by norm_num) (f := fun z ↦ g (ψ z))
    (f₁ := fun z ↦ n₁.1 * d 0 (ψ z) + n₁.2 * d 1 (ψ z))
    (f₂ := fun z ↦ n₂.1 * d 0 (ψ z) + n₂.2 * d 1 (ψ z))
    (f₁₂ := fun z ↦ n₂.1 * (n₁.1 * e 0 0 (ψ z) + n₁.2 * e 1 0 (ψ z)) +
      n₂.2 * (n₁.1 * e 0 1 (ψ z) + n₁.2 * e 1 1 (ψ z)))
    hcg.continuousOn (by fun_prop) (by fun_prop) (by fun_prop)
    (fun z _ ↦ eg z) (fun z _ ↦ eg' z)
    (fun z _ ↦ ((ed 0 z).const_mul n₂.1).fun_add ((ed 1 z).const_mul n₂.2))
  have h₀ : ψ (0, 0) = y := by simp [ψ, cornerMap]
  have hQi {f : ℝ × ℝ → ℝ} (hf : Continuous f) : IntegrableOn f Q :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have mg : (∫ z in Q, g (ψ z) ^ 2) ≤ A :=
    (setIntegral_corner_le hdet hP hsub (hg.pow 2) (fun _ ↦ sq_nonneg _) ig).trans bg
  have md (i : Fin 2) : (∫ z in Q, d i (ψ z) ^ 2) ≤ A :=
    (setIntegral_corner_le hdet hP hsub ((hd i).pow 2) (fun _ ↦ sq_nonneg _) (id i)).trans (bd i)
  have me (i k : Fin 2) : (∫ z in Q, e i k (ψ z) ^ 2) ≤ A :=
    (setIntegral_corner_le hdet hP hsub ((he i k).pow 2) (fun _ ↦ sq_nonneg _) (ie i k)).trans
      (be i k)
  have two {c c' : ℝ} (hc : |c| ≤ 1) (hc' : |c'| ≤ 1) (p q : ℝ) :
      (c * p + c' * q) ^ 2 ≤ 2 * p ^ 2 + 2 * q ^ 2 := by
    have k₁ : (c * p) ^ 2 ≤ p ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg p) ((sq_le_one_iff_abs_le_one c).mpr hc)
    have k₂ : (c' * q) ^ 2 ≤ q ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg q) ((sq_le_one_iff_abs_le_one c').mpr hc')
    nlinarith only [k₁, k₂, sq_nonneg (c * p - c' * q)]
  have m₁ {n : ℝ × ℝ} (hn : |n.1| ≤ 1 ∧ |n.2| ≤ 1) :
      (∫ z in Q, (n.1 * d 0 (ψ z) + n.2 * d 1 (ψ z)) ^ 2) ≤ 4 * A := by
    have hle := setIntegral_mono_on (hQi (by fun_prop :
        Continuous fun z ↦ (n.1 * d 0 (ψ z) + n.2 * d 1 (ψ z)) ^ 2))
      (hQi (by fun_prop : Continuous fun z ↦ 2 * d 0 (ψ z) ^ 2 + 2 * d 1 (ψ z) ^ 2)) hQ
      fun z _ ↦ two hn.1 hn.2 (d 0 (ψ z)) (d 1 (ψ z))
    rw [integral_add (hQi (by fun_prop)) (hQi (by fun_prop)), integral_const_mul,
      integral_const_mul] at hle
    linarith only [hle, md 0, md 1]
  have m₂ : (∫ z in Q, (n₂.1 * (n₁.1 * e 0 0 (ψ z) + n₁.2 * e 1 0 (ψ z)) +
      n₂.2 * (n₁.1 * e 0 1 (ψ z) + n₁.2 * e 1 1 (ψ z))) ^ 2) ≤ 16 * A := by
    have hle := setIntegral_mono_on (hQi (by fun_prop :
        Continuous fun z ↦ (n₂.1 * (n₁.1 * e 0 0 (ψ z) + n₁.2 * e 1 0 (ψ z)) +
          n₂.2 * (n₁.1 * e 0 1 (ψ z) + n₁.2 * e 1 1 (ψ z))) ^ 2))
      (hQi (by fun_prop : Continuous fun z ↦ (4 * e 0 0 (ψ z) ^ 2 + 4 * e 1 0 (ψ z) ^ 2) +
        (4 * e 0 1 (ψ z) ^ 2 + 4 * e 1 1 (ψ z) ^ 2))) hQ fun z _ ↦ by
          have k₁ := two h₂.1 h₂.2 (n₁.1 * e 0 0 (ψ z) + n₁.2 * e 1 0 (ψ z))
            (n₁.1 * e 0 1 (ψ z) + n₁.2 * e 1 1 (ψ z))
          have k₂ := two h₁.1 h₁.2 (e 0 0 (ψ z)) (e 1 0 (ψ z))
          have k₃ := two h₁.1 h₁.2 (e 0 1 (ψ z)) (e 1 1 (ψ z))
          linarith only [k₁, k₂, k₃]
    rw [integral_add (hQi (by fun_prop)) (hQi (by fun_prop)),
      integral_add (hQi (by fun_prop)) (hQi (by fun_prop)),
      integral_add (hQi (by fun_prop)) (hQi (by fun_prop)), integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul] at hle
    linarith only [hle, me 0 0, me 1 0, me 0 1, me 1 1]
  have hroot {r : ℝ} (hr : 0 ≤ r) {f : ℝ × ℝ → ℝ} (hf : (∫ z in Q, f z ^ 2) ≤ r ^ 2 * A) :
      localSquareNorm volume Q f ≤ r * √A := by
    unfold localSquareNorm
    simp only [Real.norm_eq_abs, sq_abs]
    refine (Real.sqrt_le_sqrt hf).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
  have r₀ := hroot zero_le_one (f := fun z ↦ g (ψ z)) (by linarith only [mg])
  have r₁ := hroot zero_le_two (f := fun z ↦ n₁.1 * d 0 (ψ z) + n₁.2 * d 1 (ψ z))
    (by linarith only [m₁ h₁])
  have r₂ := hroot zero_le_two (f := fun z ↦ n₂.1 * d 0 (ψ z) + n₂.2 * d 1 (ψ z))
    (by linarith only [m₁ h₂])
  have r₃ := hroot (by norm_num : (0 : ℝ) ≤ 4) (f := fun z ↦
    n₂.1 * (n₁.1 * e 0 0 (ψ z) + n₁.2 * e 1 0 (ψ z)) +
      n₂.2 * (n₁.1 * e 0 1 (ψ z) + n₁.2 * e 1 1 (ψ z))) (by linarith only [m₂])
  have hfin : |g y| ≤ 8 * √A := by
    have h' : |g (ψ (0, 0))| ≤ _ := h
    rw [h₀] at h'
    have e₁ : ((1 : ℝ) / 2 - 0)⁻¹ = 2 := by norm_num
    have e₂ : (1 : ℝ) / 2 - 0 = 1 / 2 := by norm_num
    rw [e₁, e₂] at h'
    linarith only [h', r₀, r₁, r₂, r₃]
  have h64 := pow_le_pow_left₀ (abs_nonneg _) hfin 2
  rw [sq_abs, mul_pow, Real.sq_sqrt hA] at h64
  linarith only [h64]

end NLW

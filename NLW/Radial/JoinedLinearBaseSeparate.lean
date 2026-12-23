module

public import NLW.Radial.JoinedLinearBasePeak
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separated averages

Proposition 5.3, step 1 of the proof (density of the sources). For the kernels `(1 + cos 2 π t) / 2`
and `1 - t²` the powers of `c (u - s)` are finite sums of products of a function of `u` and a
function of `s`. So an integral of `c (u - s) ^ n f (z - u e + s e)` over a fixed interval of `s`,
where `u` is the coordinate of `z` along `e`, is a finite sum of products of trigonometric,
respectively ordinary, polynomials in `u` with smooth functions which do not depend on this
coordinate. The average of `f` in the direction `e` is given by such an integral if `f` is periodic
in this direction, and near the slab if `f` is supported in a thin slab. -/

public section

open Function MeasureTheory Set
open scoped ContDiff

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "I₀" => Icc (-(1 / 2) : ℝ) (1 / 2)

section Kernels

/-- The kernel of the averages in a periodic variable. -/
@[expose] noncomputable def joinedLinearBaseCosine (t : ℝ) : ℝ := (1 + Real.cos (2 * Real.pi * t))
    / 2

/-- The kernel of the averages in a variable of the line. -/
@[expose] def joinedLinearBaseParabola (t : ℝ) : ℝ := 1 - t ^ 2

theorem isJoinedLinearBasePeak_cosine : IsJoinedLinearBasePeak joinedLinearBaseCosine where
  smooth := (contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul
      contDiff_id))).div_const _
  zero := by
    rw [joinedLinearBaseCosine, mul_zero, Real.cos_zero]
    norm_num
  nonneg t _ := div_nonneg (by linarith [Real.neg_one_le_cos (2 * Real.pi * t)]) zero_le_two
  lt_one t ht h := by
    have hπ := Real.pi_pos
    have h₁ : Real.cos (2 * Real.pi * t) ≠ 1 := fun hc => by
      have h₂ := (Real.cos_eq_one_iff_of_lt_of_lt (x := 2 * Real.pi * t)
        (by nlinarith [ht.1]) (by nlinarith [ht.2])).1 hc
      rcases mul_eq_zero.1 h₂ with h₃ | h₃
      · linarith
      · exact h h₃
    have h₂ := lt_of_le_of_ne (Real.cos_le_one _) h₁
    rw [joinedLinearBaseCosine]
    linarith

theorem isJoinedLinearBasePeak_parabola : IsJoinedLinearBasePeak joinedLinearBaseParabola where
  smooth := contDiff_const.sub (contDiff_id.pow 2)
  zero := by
    rw [joinedLinearBaseParabola]
    norm_num
  nonneg t ht := by
    rw [joinedLinearBaseParabola]
    nlinarith [ht.1, ht.2]
  lt_one t _ h := by
    rw [joinedLinearBaseParabola]
    linarith [pow_pos (abs_pos.2 h) 2, sq_abs t]

theorem periodic_joinedLinearBaseCosine : Function.Periodic joinedLinearBaseCosine 1 := fun t => by
  rw [joinedLinearBaseCosine, joinedLinearBaseCosine, mul_add, mul_one, Real.cos_add_two_pi]

/-- The kernel `c (u - s)` is a sum of three products. -/
structure IsJoinedLinearBaseSplit (c : ℝ → ℝ) (a b : Fin 3 → ℝ → ℝ) : Prop where
  peak : IsJoinedLinearBasePeak c
  smooth : ∀ j, ContDiff ℝ ∞ (b j)
  split : ∀ u s, c (u - s) = ∑ j, a j u * b j s

theorem isJoinedLinearBaseSplit_cosine : IsJoinedLinearBaseSplit joinedLinearBaseCosine
    ![fun _ => 1, fun u => Real.cos (2 * Real.pi * u), fun u => Real.sin (2 * Real.pi * u)]
    ![fun _ => 1 / 2, fun s => Real.cos (2 * Real.pi * s) / 2,
      fun s => Real.sin (2 * Real.pi * s) / 2] where
  peak := isJoinedLinearBasePeak_cosine
  smooth j := by
    have h : ContDiff ℝ ∞ fun s : ℝ => 2 * Real.pi * s := contDiff_const.mul contDiff_id
    fin_cases j
    · exact contDiff_const
    · exact (Real.contDiff_cos.comp h).div_const _
    · exact (Real.contDiff_sin.comp h).div_const _
  split u s := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [joinedLinearBaseCosine, mul_sub, Real.cos_sub]
    ring

theorem isJoinedLinearBaseSplit_parabola : IsJoinedLinearBaseSplit joinedLinearBaseParabola
    ![fun _ => 1, fun u => u, fun u => u ^ 2] ![fun s => 1 - s ^ 2, fun s => 2 * s, fun _ => -1]
        where
  peak := isJoinedLinearBasePeak_parabola
  smooth j := by
    fin_cases j
    · exact contDiff_const.sub (contDiff_id.pow 2)
    · exact contDiff_const.mul contDiff_id
    · exact contDiff_const
  split u s := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [joinedLinearBaseParabola]
    ring

end Kernels

section Average

variable {c : ℝ → ℝ} {φ : E →L[ℝ] ℝ} {e : E}

/-- The average read along the line through the point in the direction `e`. -/
private theorem average_eq_line (n : ℕ) (f : E → ℝ) (z : E) :
    joinedLinearBaseAverage c n e f z = (∫ t in I₀, c t ^ n)⁻¹ *
      ∫ s in (φ z - 1 / 2)..(φ z + 1 / 2), c (φ z - s) ^ n * f (z - φ z • e + s • e) := by
  rw [joinedLinearBaseAverage, smul_eq_mul]
  congr 1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have h := intervalIntegral.integral_comp_sub_left (a := -(1 / 2)) (b := 1 / 2)
    (fun s => c (φ z - s) ^ n * f (z - φ z • e + s • e)) (φ z)
  rw [sub_neg_eq_add] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun t _ => ?_
  change c t ^ n • f (z - t • e) = c (φ z - (φ z - t)) ^ n * f (z - φ z • e + (φ z - t) • e)
  rw [sub_sub_cancel, sub_smul, smul_eq_mul]
  congr 2
  abel

/-- The average of a periodic function. -/
theorem joinedLinearBaseAverage_periodic (hc : Function.Periodic c 1) (n : ℕ)
    {f : E → ℝ} (hf : ∀ z, f (z + e) = f z) (z : E) :
    joinedLinearBaseAverage c n e f z = (∫ t in I₀, c t ^ n)⁻¹ *
      ∫ s in Icc (0 : ℝ) 1, c (φ z - s) ^ n * f (z - φ z • e + s • e) := by
  rw [average_eq_line]
  congr 1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hp : Function.Periodic (fun s => c (φ z - s) ^ n * f (z - φ z • e + s • e)) 1 := fun s => by
    have h₁ : c (φ z - (s + 1)) = c (φ z - s) := by
      rw [← hc (φ z - (s + 1))]
      congr 1
      ring
    have h₂ : z - φ z • e + (s + 1) • e = z - φ z • e + s • e + e := by
      rw [add_smul, one_smul, add_assoc]
    change c (φ z - (s + 1)) ^ n * f (z - φ z • e + (s + 1) • e) = _
    rw [h₁, h₂, hf]
  have h := hp.intervalIntegral_add_eq (φ z - 1 / 2) 0
  rw [zero_add] at h
  rw [← h]
  congr 1
  ring

/-- The average of a function supported in a thin slab, near this slab. -/
theorem joinedLinearBaseAverage_support (hφ : φ e = 1) (n : ℕ) {f : E → ℝ}
    (hf : ∀ z, 1 / 8 ≤ |φ z| → f z = 0) {z : E} (hz : |φ z| < 1 / 4) :
    joinedLinearBaseAverage c n e f z = (∫ t in I₀, c t ^ n)⁻¹ *
      ∫ s in Icc (-(1 / 4) : ℝ) (1 / 4), c (φ z - s) ^ n * f (z - φ z • e + s • e) := by
  rw [average_eq_line]
  congr 1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have hs : support (fun s => c (φ z - s) ^ n * f (z - φ z • e + s • e)) ⊆ Ioo (-(1 / 8)) (1 / 8)
      := by
    intro s hs
    rw [mem_Ioo, ← abs_lt]
    by_contra h
    refine hs ?_
    have h₁ : φ (z - φ z • e + s • e) = s := by
      rw [map_add, map_sub, map_smul, map_smul, hφ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
        sub_self, zero_add]
    change c (φ z - s) ^ n * f (z - φ z • e + s • e) = 0
    rw [hf _ (by rw [h₁]; exact not_lt.1 h), mul_zero]
  rw [abs_lt] at hz
  rw [intervalIntegral.integral_eq_integral_of_support_subset (hs.trans fun s hs =>
      ⟨by linarith [hs.1, hz.2], by linarith [hs.2, hz.1]⟩),
    intervalIntegral.integral_eq_integral_of_support_subset (hs.trans fun s hs =>
      ⟨by linarith [hs.1], by linarith [hs.2]⟩)]

/-- The integrals of `c (φ z - s) ^ n` times the translates of `f` over a fixed interval are finite
sums of products of functions of the coordinate `φ z` and of smooth functions which do not depend on
this coordinate. -/
theorem IsJoinedLinearBaseSplit.exists_sum {a b : Fin 3 → ℝ → ℝ} (h : IsJoinedLinearBaseSplit c a b)
    (hφ : φ e = 1) {A : Fin 3 → joinedSmoothAlgebra E}
    (hA : ∀ j z, (A j : E → ℝ) z = a j (φ z)) (f : joinedSmoothAlgebra E) (p q C : ℝ) (n : ℕ) :
    ∃ g : (Fin n → Fin 3) → joinedSmoothAlgebra E,
      (∀ i (t : ℝ) z, (g i : E → ℝ) (z + t • e) = (g i : E → ℝ) z) ∧
      (∀ i w, φ w = 0 → (∀ z, (f : E → ℝ) (z + w) = (f : E → ℝ) z) →
        ∀ z, (g i : E → ℝ) (z + w) = (g i : E → ℝ) z) ∧
      ∀ z, ((∑ i, (∏ k, A (i k)) * g i : joinedSmoothAlgebra E) : E → ℝ) z =
        C * ∫ s in Icc p q, c (φ z - s) ^ n * (f : E → ℝ) (z - φ z • e + s • e) := by
  have hf := joinedSmoothAlgebra_contDiff f
  let F : (Fin n → Fin 3) → E → ℝ → ℝ := fun i z s =>
    (∏ k, b (i k) s) * (f : E → ℝ) (z - φ z • e + s • e)
  have hF (i : Fin n → Fin 3) : ContDiff ℝ ∞ (uncurry (F i)) :=
    (contDiff_prod fun k _ => (h.smooth (i k)).comp contDiff_snd).mul (hf.comp
      ((contDiff_fst.sub ((φ.contDiff.comp contDiff_fst).smul contDiff_const)).add
        (contDiff_snd.smul contDiff_const)))
  have hG (i : Fin n → Fin 3) : ContDiff ℝ ∞ fun z => C * ∫ s in Icc p q, F i z s :=
    contDiff_const.mul ((hF i).parametric_integral isCompact_Icc Subset.rfl measure_Icc_lt_top.ne)
  refine ⟨fun i => ⟨_, mem_joinedSmoothAlgebra (hG i)⟩, fun i t z => ?_, fun i w hw hfw z => ?_,
    fun z => ?_⟩
  · have h₁ : z + t • e - φ (z + t • e) • e = z - φ z • e := by
      rw [map_add, map_smul, hφ, smul_eq_mul, mul_one, add_smul]
      abel
    change C * (∫ s in Icc p q, F i (z + t • e) s) = C * ∫ s in Icc p q, F i z s
    simp only [F, h₁]
  · have h₁ (s : ℝ) : z + w - φ (z + w) • e + s • e = z - φ z • e + s • e + w := by
      rw [map_add, hw, add_zero]
      abel
    change C * (∫ s in Icc p q, F i (z + w) s) = C * ∫ s in Icc p q, F i z s
    simp only [F, h₁, hfw]
  · have hsum : ((∑ i, (∏ k, A (i k)) * (⟨fun z => C * ∫ s in Icc p q, F i z s,
        mem_joinedSmoothAlgebra (hG i)⟩ : joinedSmoothAlgebra E) : joinedSmoothAlgebra E) : E → ℝ)
            z =
        ∑ i : Fin n → Fin 3, (∏ k, a (i k) (φ z)) * (C * ∫ s in Icc p q, F i z s) := by
      simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, MulMemClass.coe_mul,
        Pi.mul_apply, SubmonoidClass.coe_finsetProd, Finset.prod_apply, hA]
    rw [hsum]
    have hint (i : Fin n → Fin 3) : IntegrableOn (fun s => (∏ k, a (i k) (φ z)) * F i z s) (Icc p
        q) :=
      (continuous_const.mul ((hF i).continuous.comp
        (continuous_const.prodMk continuous_id))).continuousOn.integrableOn_Icc
    have h₁ : ∫ s in Icc p q, c (φ z - s) ^ n * (f : E → ℝ) (z - φ z • e + s • e) =
        ∑ i : Fin n → Fin 3, ∫ s in Icc p q, (∏ k, a (i k) (φ z)) * F i z s := by
      rw [← integral_finsetSum _ fun i _ => hint i]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      change c (φ z - s) ^ n * _ = ∑ i : Fin n → Fin 3, _ * ((∏ k, b (i k) s) * _)
      rw [h.split, Fintype.sum_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.prod_mul_distrib, mul_assoc]
    rw [h₁, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
    ring

end Average

end NLW

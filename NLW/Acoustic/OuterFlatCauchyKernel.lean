module

public import NLW.Acoustic.OuterFlatCauchyTrig

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Approximation by trigonometric polynomials

Appendix B.2: averages with powers of a positive trigonometric kernel commute with the derivatives,
do not increase the supremum, and converge at a rate depending on one derivative.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped Topology ContDiff

/-- The positive kernel, with its maximum on the period lattice. -/
@[expose] noncomputable def flatKernel (x : FlatPoint) : ℝ := ∏ l, (1 + flatCos l x) / 2

theorem isFlat_kernel : IsFlat flatKernel :=
  ⟨contDiff_prod fun l _ ↦ (contDiff_const.add (isFlat_cos l).smooth).div_const 2, fun m x ↦
    Finset.prod_congr rfl fun l _ ↦ by rw [(isFlat_cos l).periodic]⟩

theorem flatKernel_nonneg (x : FlatPoint) : 0 ≤ flatKernel x :=
  Finset.prod_nonneg fun l _ ↦ by
    have := Real.neg_one_le_cos (2 * Real.pi * flatCoord l x)
    unfold flatCos
    linarith only [this]

theorem flatKernel_le_one (x : FlatPoint) : flatKernel x ≤ 1 :=
  (Finset.prod_le_prod₀ (g := fun _ ↦ (1 : ℝ)) (fun l _ ↦ by
    have := Real.neg_one_le_cos (2 * Real.pi * flatCoord l x)
    unfold flatCos
    linarith only [this]) fun l _ ↦ by
    have := Real.cos_le_one (2 * Real.pi * flatCoord l x)
    unfold flatCos
    linarith only [this]).trans_eq Finset.prod_const_one

theorem flatKernel_zero : flatKernel 0 = 1 := by
  unfold flatKernel flatCos
  refine Finset.prod_eq_one fun l _ ↦ ?_
  have h : flatCoord l 0 = 0 := by rcases l with i | i <;> fin_cases i <;> simp [flatCoord]
  rw [h, mul_zero, Real.cos_zero]
  norm_num

theorem isFlat_kernel_pow (N : ℕ) : IsFlat fun x ↦ flatKernel x ^ N :=
  ⟨isFlat_kernel.smooth.pow N, fun l x ↦ by rw [isFlat_kernel.periodic]⟩

/-- The mass of a power of the kernel. -/
@[expose] noncomputable def flatMass (N : ℕ) : ℝ := ∫ y, flatKernel y ^ N ∂flatMeasure

theorem flatMass_pos (N : ℕ) : 0 < flatMass N := by
  have hc := isFlat_kernel_pow N
  have h₀ : 0 ≤ flatMass N := integral_nonneg fun x ↦ pow_nonneg (flatKernel_nonneg x) N
  refine h₀.lt_of_ne fun h ↦ ?_
  have h₁ : flatNorm (fun x ↦ flatKernel x ^ N) = 0 := by
    have h₂ : flatNorm (fun x ↦ flatKernel x ^ N) ^ 2 ≤ flatMass N := by
      rw [sq_flatNorm]
      refine integral_mono (integrable_flat (hc.continuous.pow 2)) (integrable_flat hc.continuous)
        fun x ↦ ?_
      have a₁ := pow_nonneg (flatKernel_nonneg x) N
      have a₂ := pow_le_one₀ (flatKernel_nonneg x) (flatKernel_le_one x) (n := N)
      exact pow_le_of_le_one a₁ a₂ two_ne_zero
    rw [← h] at h₂
    exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h₂ (sq_nonneg _))
  have h₃ := hc.eq_zero h₁ 0
  rw [flatKernel_zero, one_pow] at h₃
  exact one_ne_zero h₃

/-- Finite sums of products of a function of `y` and a trigonometric
polynomial of `x`. -/
private def IsSeparated (n : ℕ) (K : FlatPoint → FlatPoint → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a b : ι → FlatPoint → ℝ), (∀ j, Continuous (a j)) ∧
    (∀ j, b j ∈ flatTrig n) ∧ ∀ x y, K x y = ∑ j, a j y * b j x

private theorem IsSeparated.mul {m n : ℕ} {K L : FlatPoint → FlatPoint → ℝ} (hK : IsSeparated m K)
    (hL : IsSeparated n L) : IsSeparated (m + n) fun x y ↦ K x y * L x y := by
  obtain ⟨ι, _, a, b, ha, hb, h⟩ := hK
  obtain ⟨κ, _, a', b', ha', hb', h'⟩ := hL
  refine ⟨ι × κ, inferInstance, fun p y ↦ a p.1 y * a' p.2 y, fun p ↦ b p.1 * b' p.2,
    fun p ↦ (ha _).mul (ha' _), fun p ↦ ?_, fun x y ↦ ?_⟩
  · unfold flatTrig
    rw [pow_add]
    exact Submodule.mul_mem_mul (hb _) (hb' _)
  · change K x y * L x y = _
    rw [h, h', Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.mul_apply]
    ring

private theorem isSeparated_one : IsSeparated 0 fun _ _ ↦ 1 :=
  ⟨Unit, inferInstance, fun _ _ ↦ 1, fun _ ↦ 1, fun _ ↦ continuous_const, fun _ ↦ by
    unfold flatTrig
    rw [pow_zero]
    exact Submodule.mem_one.mpr ⟨1, map_one _⟩, fun x y ↦ by simp⟩

private theorem isSeparated_factor (l : BootLetter) :
    IsSeparated 1 fun x y ↦ (1 + flatCos l (y - x)) / 2 := by
  refine ⟨Fin 3, inferInstance, ![fun _ ↦ 1 / 2, fun y ↦ flatCos l y / 2, fun y ↦ flatSin l y / 2],
    ![1, flatCos l, flatSin l], fun j ↦ ?_, fun j ↦ ?_, fun x y ↦ ?_⟩
  · fin_cases j
    · exact continuous_const
    · exact (isFlat_cos l).continuous.div_const 2
    · exact (isFlat_sin l).continuous.div_const 2
  · unfold flatTrig
    rw [pow_one]
    fin_cases j
    · exact one_mem_flatGen
    · exact flatCos_mem l
    · exact flatSin_mem l
  · have h : flatCos l (y - x) = flatCos l y * flatCos l x + flatSin l y * flatSin l x := by
      have e : flatCoord l (y - x) = flatCoord l y - flatCoord l x := by
        have := flatCoord_add l (y - x) x
        rw [sub_add_cancel] at this
        linarith only [this]
      unfold flatCos flatSin
      rw [e, mul_sub, Real.cos_sub]
    rw [Fin.sum_univ_three]
    change (1 + flatCos l (y - x)) / 2 = 1 / 2 * 1 + flatCos l y / 2 * flatCos l x + flatSin l y / 2 * flatSin l x
    rw [h]
    ring

private theorem isSeparated_kernel (N : ℕ) :
    IsSeparated (4 * N) fun x y ↦ flatKernel (y - x) ^ N := by
  have h₁ (s : Finset BootLetter) :
      IsSeparated s.card fun x y ↦ ∏ l ∈ s, (1 + flatCos l (y - x)) / 2 := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using isSeparated_one
    | insert l s hl ih =>
      simp only [Finset.prod_insert hl]
      rw [Finset.card_insert_of_notMem hl, add_comm]
      exact (isSeparated_factor l).mul ih
  have h₂ : IsSeparated 4 fun x y ↦ flatKernel (y - x) := h₁ Finset.univ
  induction N with
  | zero => simpa using isSeparated_one
  | succ N ih =>
    simp only [pow_succ]
    exact ih.mul h₂

/-- The average with a power of the kernel. -/
@[expose] noncomputable def flatAverage (N : ℕ) (f : FlatPoint → ℝ) (x : FlatPoint) : ℝ :=
  (flatMass N)⁻¹ * ∫ y, flatKernel y ^ N * f (y + x) ∂flatMeasure

variable {f : FlatPoint → ℝ} {M : ℝ}

private theorem average_eq (hf : IsFlat f) (N : ℕ) (x : FlatPoint) :
    flatAverage N f x = (flatMass N)⁻¹ * ∫ y, flatKernel (y - x) ^ N * f y ∂flatMeasure := by
  have h := integral_flat_translate (f := fun y ↦ flatKernel (y - x) ^ N * f y)
    ((by simpa only [sub_eq_add_neg] using (isFlat_kernel_pow N).translate (-x) :
      IsFlat fun y ↦ flatKernel (y - x) ^ N).mul hf) x
  simp only [add_sub_cancel_right] at h
  rw [flatAverage, h]

/-- Averages are trigonometric polynomials. -/
theorem flatAverage_mem (hf : IsFlat f) (N : ℕ) : flatAverage N f ∈ flatTrig (4 * N) := by
  obtain ⟨ι, _, a, b, ha, hb, h⟩ := isSeparated_kernel N
  have e : flatAverage N f =
      ∑ j, ((flatMass N)⁻¹ * ∫ y, a j y * f y ∂flatMeasure) • b j := by
    funext x
    rw [average_eq hf]
    simp only [h, Finset.sum_mul]
    have e₀ : ∫ y, ∑ j, a j y * b j x * f y ∂flatMeasure =
        ∑ j, ∫ y, a j y * b j x * f y ∂flatMeasure :=
      integral_finsetSum _ fun j _ ↦ integrable_flat (((ha j).mul continuous_const).mul
        hf.continuous)
    rw [e₀, Finset.mul_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have e₁ : ∫ y, a j y * b j x * f y ∂flatMeasure = b j x * ∫ y, a j y * f y ∂flatMeasure := by
      rw [← integral_const_mul]
      congr 1
      funext y
      ring
    rw [e₁, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hb j)

theorem isFlat_average (hf : IsFlat f) (N : ℕ) : IsFlat (flatAverage N f) :=
  (isFlatTrial_trig _).flat _ (flatAverage_mem hf N)

private theorem average_single (hf : IsFlat f) (N : ℕ) (l : BootLetter) :
    flatWord [l] (flatAverage N f) = flatAverage N (flatWord [l] f) := by
  funext x
  refine flatWord_single_eq (isFlat_average hf N) l x ?_
  have hk := (isFlat_kernel_pow N).continuous
  have h := hasDerivAt_flat_integral (t₀ := 0) (s := univ)
    (g := fun s y ↦ flatKernel y ^ N * f (y + (x + s • flatDir l)))
    (g' := fun s y ↦ flatKernel y ^ N * flatWord [l] f (y + (x + s • flatDir l)))
    Filter.univ_mem (fun s _ ↦ hk.mul (hf.continuous.comp (by fun_prop)))
    (fun s _ y ↦ by
      have := (hasDerivAt_flatWord hf l (y + x) s).const_mul (flatKernel y ^ N)
      simpa only [add_assoc] using this)
    ((hk.comp continuous_snd).mul ((hf.word [l]).continuous.comp (by fun_prop))).continuousOn
  simp only [zero_smul, add_zero] at h
  exact h.const_mul _

/-- Averages commute with the derivatives. -/
theorem flatWord_average (hf : IsFlat f) (N : ℕ) (w : List BootLetter) :
    flatWord w (flatAverage N f) = flatAverage N (flatWord w f) := by
  induction w with
  | nil => rfl
  | cons l w ih => rw [flatWord_cons, ih, average_single (hf.word w), ← flatWord_cons]

/-- Averages do not increase the supremum. -/
theorem abs_flatAverage_le (hf : IsFlat f) (hM : ∀ x, |f x| ≤ M) (N : ℕ) (x : FlatPoint) :
    |flatAverage N f x| ≤ M := by
  have hZ := flatMass_pos N
  have hk := (isFlat_kernel_pow N).continuous
  have h₁ : |∫ y, flatKernel y ^ N * f (y + x) ∂flatMeasure| ≤ flatMass N * M := by
    refine abs_integral_le_integral_abs.trans ?_
    rw [flatMass, ← integral_mul_const]
    refine integral_mono (integrable_flat (hk.mul (hf.translate x).continuous).abs)
      (integrable_flat (hk.mul continuous_const)) fun y ↦ ?_
    have h₂ := pow_nonneg (flatKernel_nonneg y) N
    change |flatKernel y ^ N * f (y + x)| ≤ _
    rw [abs_mul, abs_of_nonneg h₂]
    exact mul_le_mul_of_nonneg_left (hM _) h₂
  rw [flatAverage, abs_mul, abs_of_pos (inv_pos.mpr hZ), inv_mul_le_iff₀ hZ]
  exact h₁

theorem FlatSup.average (hf : IsFlat f) {k : ℕ} (h : FlatSup k f M) (N : ℕ) :
    FlatSup k (flatAverage N f) M := fun w hw x ↦ by
  rw [flatWord_average hf]
  exact abs_flatAverage_le (hf.word w) (h w hw) N x

/-- The kernel concentrates on the period lattice. -/
private theorem integral_kernel_cos (N : ℕ) (l : BootLetter) :
    (N + 2) * ∫ y, flatKernel y ^ (N + 1) * (1 - flatCos l y) ∂flatMeasure = flatMass (N + 1) := by
  classical
  have hF : IsFlat fun y ↦ flatKernel y ^ (N + 1) * flatSin l y :=
    (isFlat_kernel_pow (N + 1)).mul (isFlat_sin l)
  have hd (y : FlatPoint) : flatWord [l] (fun y ↦ flatKernel y ^ (N + 1) * flatSin l y) y =
      2 * Real.pi * (flatKernel y ^ (N + 1) - (N + 2) *
        (flatKernel y ^ (N + 1) * (1 - flatCos l y))) := by
    refine flatWord_single_eq hF l y ?_
    set K : ℝ := ∏ m ∈ Finset.univ.erase l, (1 + flatCos m y) / 2 with hK
    have hline (s : ℝ) : flatKernel (y + s • flatDir l) =
        (1 + Real.cos (2 * Real.pi * (flatCoord l y + s))) / 2 * K := by
      unfold flatKernel
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
      congr 1
      · unfold flatCos
        rw [flatCoord_add, flatCoord_smul, flatCoord_dir, ite_eq_left rfl, mul_one]
      · refine Finset.prod_congr rfl fun m hm ↦ ?_
        unfold flatCos
        rw [flatCoord_add, flatCoord_smul, flatCoord_dir, ite_eq_right (Finset.ne_of_mem_erase hm),
          mul_zero, add_zero]
    have hsin (s : ℝ) : flatSin l (y + s • flatDir l) =
        Real.sin (2 * Real.pi * (flatCoord l y + s)) := by
      unfold flatSin
      rw [flatCoord_add, flatCoord_smul, flatCoord_dir, ite_eq_left rfl, mul_one]
    simp only [hline, hsin]
    have ha : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * (flatCoord l y + s)) (2 * Real.pi) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (flatCoord l y)).const_mul (2 * Real.pi)
    refine ((((ha.cos.const_add 1).div_const 2).mul_const K).pow (N + 1) |>.mul
      ha.sin).congr_deriv ?_
    have hk₀ := hline 0
    rw [zero_smul, add_zero] at hk₀
    have hsq := Real.sin_sq_add_cos_sq (2 * Real.pi * (flatCoord l y + 0))
    have hcos : flatCos l y = Real.cos (2 * Real.pi * (flatCoord l y + 0)) := by
      rw [add_zero]
      rfl
    rw [hcos, hk₀]
    simp only [Nat.add_sub_cancel, Pi.pow_apply]
    set C := Real.cos (2 * Real.pi * (flatCoord l y + 0))
    set D := Real.sin (2 * Real.pi * (flatCoord l y + 0))
    push_cast
    rw [pow_succ]
    linear_combination (-(Real.pi * (N + 1) * K * ((1 + C) / 2 * K) ^ N)) * hsq
  have h₀ := integral_flatWord_single hF l
  simp only [hd] at h₀
  have hk := (isFlat_kernel_pow (N + 1)).continuous
  have hc : Continuous fun y ↦ flatKernel y ^ (N + 1) * (1 - flatCos l y) :=
    hk.mul (continuous_const.sub (isFlat_cos l).continuous)
  rw [integral_const_mul] at h₀
  have h₁ : ∫ y, (flatKernel y ^ (N + 1) - (N + 2) * (flatKernel y ^ (N + 1) * (1 - flatCos l y)))
      ∂flatMeasure = _ := integral_sub (integrable_flat hk) (integrable_flat (hc.const_mul _))
  rw [h₁, integral_const_mul] at h₀
  have h₂ := (mul_eq_zero.mp h₀).resolve_left (by positivity)
  rw [flatMass]
  linarith only [h₂]

/-- The increment of a function with bounded first derivatives. -/
private theorem sq_increment_le (hf : IsFlat f) (hM : FlatSup 1 f M) (x y : FlatPoint) :
    (f (y + x) - f x) ^ 2 ≤ M ^ 2 / 2 * ∑ l, (1 - flatCos l y) := by
  -- The nearest representative.
  let r (l : BootLetter) : ℝ := flatCoord l y - round (flatCoord l y)
  have hstep (l : BootLetter) (z : FlatPoint) (s : ℝ) : |f (z + s • flatDir l) - f z| ≤ M * |s| := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := M) (s := univ)
      (f := fun s ↦ f (z + s • flatDir l)) (f' := fun s ↦ flatWord [l] f (z + s • flatDir l))
      (x := 0) (y := s) (fun s _ ↦ (hasDerivAt_flatWord hf l z s).hasDerivWithinAt)
      (fun s _ ↦ hM [l] le_rfl _) convex_univ (mem_univ _) (mem_univ _)
    simpa using h
  have hint (l : BootLetter) (n : ℤ) (z : FlatPoint) (g : FlatPoint → ℝ)
      (hg : ∀ l x, g (x + flatDir l) = g x) (s : ℝ) :
      g (z + s • flatDir l) = g (z + (s - n) • flatDir l) := by
    have hp : Function.Periodic (fun s : ℝ ↦ g (z + s • flatDir l)) 1 := fun s ↦ by
      change g (z + (s + 1) • flatDir l) = g (z + s • flatDir l)
      rw [add_smul, one_smul, ← add_assoc, hg]
    have h := hp.sub_int_mul_eq (x := s) n
    rw [mul_one] at h
    exact h.symm
  have hy := flatDir_sum y
  have habs : |f (y + x) - f x| ≤ M * ∑ l, |r l| := by
    have e₁ : f (y + x) = f (x + r (Sum.inl 0) • flatDir (Sum.inl 0) +
        r (Sum.inl 1) • flatDir (Sum.inl 1) + r (Sum.inr 0) • flatDir (Sum.inr 0) +
          r (Sum.inr 1) • flatDir (Sum.inr 1)) := by
      have hp := hf.periodic
      rw [← hint (Sum.inr 1) (round (flatCoord (Sum.inr 1) y)) _ f hp,
        add_right_comm _ (r (Sum.inr 0) • _),
        ← hint (Sum.inr 0) (round (flatCoord (Sum.inr 0) y)) _ f hp]
      rw [add_right_comm _ (r (Sum.inl 1) • _), add_right_comm _ (r (Sum.inl 1) • _),
        ← hint (Sum.inl 1) (round (flatCoord (Sum.inl 1) y)) _ f hp,
        add_right_comm _ (r (Sum.inl 0) • _), add_right_comm _ (r (Sum.inl 0) • _),
        add_right_comm _ (r (Sum.inl 0) • _),
        ← hint (Sum.inl 0) (round (flatCoord (Sum.inl 0) y)) _ f hp]
      congr 1
      conv_lhs => rw [hy]
      have c₀ : flatCoord (Sum.inl 0) y = y.2.1 := rfl
      have c₁ : flatCoord (Sum.inl 1) y = y.2.2 := rfl
      have c₂ : flatCoord (Sum.inr 0) y = y.1.1 := rfl
      have c₃ : flatCoord (Sum.inr 1) y = y.1.2 := rfl
      rw [c₀, c₁, c₂, c₃]
      abel
    rw [e₁, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two]
    have a₁ := hstep (Sum.inl 0) x (r (Sum.inl 0))
    have a₂ := hstep (Sum.inl 1) (x + r (Sum.inl 0) • flatDir (Sum.inl 0)) (r (Sum.inl 1))
    have a₃ := hstep (Sum.inr 0) (x + r (Sum.inl 0) • flatDir (Sum.inl 0) +
      r (Sum.inl 1) • flatDir (Sum.inl 1)) (r (Sum.inr 0))
    have a₄ := hstep (Sum.inr 1) (x + r (Sum.inl 0) • flatDir (Sum.inl 0) +
      r (Sum.inl 1) • flatDir (Sum.inl 1) + r (Sum.inr 0) • flatDir (Sum.inr 0)) (r (Sum.inr 1))
    rw [abs_le] at a₁ a₂ a₃ a₄ ⊢
    constructor <;> linarith only [a₁.1, a₁.2, a₂.1, a₂.2, a₃.1, a₃.2, a₄.1, a₄.2]
  have hr (l : BootLetter) : |r l| ^ 2 ≤ (1 - flatCos l y) / 8 := by
    have h₁ : |r l| ≤ 1 / 2 := abs_sub_round _
    have h₂ : flatCos l y = Real.cos (2 * Real.pi * |r l|) := by
      have e : 2 * Real.pi * |r l| = |2 * Real.pi * r l| := by
        rw [abs_mul, abs_of_pos Real.two_pi_pos]
      rw [e, Real.cos_abs]
      have e₂ : 2 * Real.pi * r l = 2 * Real.pi * flatCoord l y -
          (round (flatCoord l y) : ℤ) * (2 * Real.pi) := by
        dsimp only [r]
        ring
      rw [e₂, Real.cos_sub_int_mul_two_pi]
      rfl
    have h₃ : Real.cos (2 * Real.pi * |r l|) = 1 - 2 * Real.sin (Real.pi * |r l|) ^ 2 := by
      have := Real.cos_two_mul (Real.pi * |r l|)
      have h₄ := Real.sin_sq_add_cos_sq (Real.pi * |r l|)
      rw [mul_assoc, this]
      linarith only [h₄]
    have h₅ : 2 * |r l| ≤ Real.sin (Real.pi * |r l|) := by
      have h₆ := Real.mul_le_sin (x := Real.pi * |r l|) (by positivity)
        (by have := mul_le_mul_of_nonneg_left h₁ Real.pi_pos.le; linarith only [this])
      have e : 2 / Real.pi * (Real.pi * |r l|) = 2 * |r l| := by
        field_simp
      rwa [e] at h₆
    have h₇ := pow_le_pow_left₀ (by positivity) h₅ 2
    rw [h₂, h₃]
    linarith only [h₇]
  have hsum : (∑ l, |r l|) ^ 2 ≤ 4 * ∑ l, |r l| ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : BootLetter ↦ (1 : ℝ)) fun l ↦ |r l|
    simpa [Finset.card_univ, Fintype.card_sum] using h
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [sq_abs, mul_pow] at h₁
  refine h₁.trans ?_
  have h₂ : ∑ l, |r l| ^ 2 ≤ (∑ l, (1 - flatCos l y)) / 8 := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun l _ ↦ hr l
  have h₃ := mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left h₂ zero_le_four))
    (sq_nonneg M)
  linarith only [h₃]

/-- The averages converge at a rate depending on the first derivatives. -/
theorem abs_flatAverage_sub_le (hf : IsFlat f) (hM : FlatSup 1 f M) (hM₁ : 1 ≤ M) (N : ℕ)
    (x : FlatPoint) : |flatAverage (N + 1) f x - f x| ≤ 2 * M / √(N + 2) := by
  set Z := flatMass (N + 1) with hZdef
  have hZ : 0 < Z := flatMass_pos (N + 1)
  have hk := (isFlat_kernel_pow (N + 1)).continuous
  have hsN : 0 < √((N : ℝ) + 2) := Real.sqrt_pos.mpr (by positivity)
  have hM₀ : 0 < M := zero_lt_one.trans_le hM₁
  let ell := 2 * M / √((N : ℝ) + 2)
  have hell : 0 < ell := by dsimp only [ell]; positivity
  have h₁ : flatAverage (N + 1) f x - f x =
      Z⁻¹ * ∫ y, flatKernel y ^ (N + 1) * (f (y + x) - f x) ∂flatMeasure := by
    have h₂ : ∫ y, (flatKernel y ^ (N + 1) * f (y + x) - flatKernel y ^ (N + 1) * f x)
        ∂flatMeasure = _ := integral_sub
      (integrable_flat (hk.mul (hf.translate x).continuous))
      (integrable_flat (hk.mul continuous_const))
    simp only [mul_sub]
    rw [h₂, integral_mul_const, mul_sub, flatAverage]
    congr 1
    change f x = Z⁻¹ * (Z * f x)
    rw [inv_mul_cancel_left₀ hZ.ne']
  have hS (l : BootLetter) : Continuous fun y ↦ flatKernel y ^ (N + 1) * (1 - flatCos l y) :=
    hk.mul (continuous_const.sub (isFlat_cos l).continuous)
  have h₃ : |∫ y, flatKernel y ^ (N + 1) * (f (y + x) - f x) ∂flatMeasure| ≤
      ∫ y, (flatKernel y ^ (N + 1) * (ell / 2) + M ^ 2 / 2 / (2 * ell) *
        ∑ l, flatKernel y ^ (N + 1) * (1 - flatCos l y)) ∂flatMeasure := by
    refine abs_integral_le_integral_abs.trans (integral_mono
      (integrable_flat (hk.mul ((hf.translate x).continuous.sub continuous_const)).abs)
      (integrable_flat ((hk.mul continuous_const).add (continuous_const.mul
        (continuous_finsetSum _ fun l _ ↦ hS l)))) fun y ↦ ?_)
    have h₄ := pow_nonneg (flatKernel_nonneg y) (N + 1)
    have h₅ : |f (y + x) - f x| ≤ ell / 2 + M ^ 2 / 2 / (2 * ell) * ∑ l, (1 - flatCos l y) := by
      have h₆ := sq_increment_le hf hM x y
      rw [← sq_abs] at h₆
      have h₇ : 2 * ell * |f (y + x) - f x| ≤ ell ^ 2 + |f (y + x) - f x| ^ 2 := by
        have := sq_nonneg (ell - |f (y + x) - f x|)
        linarith only [this]
      refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * ell)
      have e : 2 * ell * (ell / 2 + M ^ 2 / 2 / (2 * ell) * ∑ l, (1 - flatCos l y)) =
          ell ^ 2 + M ^ 2 / 2 * ∑ l, (1 - flatCos l y) := by field_simp
      rw [e]
      linarith only [h₆, h₇]
    change |flatKernel y ^ (N + 1) * (f (y + x) - f x)| ≤ _
    rw [abs_mul, abs_of_nonneg h₄]
    refine (mul_le_mul_of_nonneg_left h₅ h₄).trans_eq ?_
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have h₈ : ∫ y, (flatKernel y ^ (N + 1) * (ell / 2) + M ^ 2 / 2 / (2 * ell) *
      ∑ l, flatKernel y ^ (N + 1) * (1 - flatCos l y)) ∂flatMeasure =
        Z * (ell / 2) + M ^ 2 / 2 / (2 * ell) * (4 * (Z / (N + 2))) := by
    have e₁ : ∫ y, (flatKernel y ^ (N + 1) * (ell / 2) + M ^ 2 / 2 / (2 * ell) *
      ∑ l, flatKernel y ^ (N + 1) * (1 - flatCos l y)) ∂flatMeasure = _ :=
      integral_add (integrable_flat (hk.mul continuous_const))
        (integrable_flat (continuous_const.mul (continuous_finsetSum _ fun l _ ↦ hS l)))
    rw [e₁, integral_mul_const, integral_const_mul,
      integral_finsetSum _ fun l _ ↦ integrable_flat (hS l)]
    have e₂ (l : BootLetter) : ∫ y, flatKernel y ^ (N + 1) * (1 - flatCos l y) ∂flatMeasure =
        Z / (N + 2) := by
      rw [eq_div_iff (by positivity), mul_comm]
      exact integral_kernel_cos N l
    simp only [e₂, Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num
    exact Or.inl rfl
  rw [h₈] at h₃
  rw [h₁, abs_mul, abs_of_pos (inv_pos.mpr hZ), inv_mul_le_iff₀ hZ]
  refine h₃.trans ?_
  have hsq := Real.mul_self_sqrt (by positivity : 0 ≤ (N : ℝ) + 2)
  have e : M ^ 2 / 2 / (2 * ell) * (4 * (Z / (N + 2))) = Z * (ell / 4) := by
    dsimp only [ell]
    set σ := √((N : ℝ) + 2)
    rw [← hsq]
    field_simp
    ring
  rw [e]
  have := mul_pos hZ hell
  change _ ≤ Z * ell
  linarith only [this]

end NLW

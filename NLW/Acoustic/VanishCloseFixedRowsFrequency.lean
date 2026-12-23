module

public import NLW.Acoustic.VanishCloseFixedRowsLinear
public import NLW.Acoustic.VanishCloseFixedRowsCalculus

import NLW.Scalar.LevelAdjointNormComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Components of the frequency on a localized symbol

Lemma 8.8. One derivative, multiplied by the scale `H`, is a multiplier of order zero on a symbol
localized at `⟨ξ⟩ ∼ 1 / H`.

* `fixedRowsFreq`: the amplitude multiplied by `2 π H ξ_i`.
* `FixedRowsSym.freq`: it is again a localized amplitude.
* `FixedRowsSym.op_freq_cutoff`: the action on `P₁` times a derivative.
* `FixedRowsSym.op_direction`: the action on a derivative, compared with the action on the bracket.
-/

public section

noncomputable section

open Function MeasureTheory

namespace NLW

local notation "J" => japaneseBracket
local notation "Λ" => (scalarBracketFrequency : Space → ℝ)
local notation "σ₁" => (fun t : ℝ ↦ Real.smoothTransition (t - 1))

/-- The amplitude multiplied by the frequency `2 π H ξ_i`. -/
@[expose] def fixedRowsFreq (H : ℝ) (i : Fin 3) (q : Space → Space → ℂ) (z ξ : Space) : ℂ :=
  ((H * (2 * Real.pi * ξ i) : ℝ) : ℂ) * q z ξ

/-- The amplitude multiplied by the direction `2 π ξ_i / Λ`. -/
@[expose] def fixedRowsDir (i : Fin 3) (q : Space → Space → ℂ) (z ξ : Space) : ℂ :=
  ((2 * Real.pi * ξ i / Λ ξ : ℝ) : ℂ) * q z ξ

theorem measurable_fixedRows_coordinate (i : Fin 3) : Measurable fun x : Space ↦ x i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable

theorem fixedRows_freq_le {H : ℝ} (hH : 0 ≤ H) (x : Space) (i : Fin 3) :
    |H * (2 * Real.pi * x i)| ≤ 2 * Real.pi * (H * J x) := by
  have hπ := Real.two_pi_pos
  rw [abs_mul, abs_mul, abs_of_nonneg hH, abs_of_pos hπ]
  calc
    _ ≤ H * (2 * Real.pi * J x) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((PiLp.norm_apply_le x i).trans (norm_le_japaneseBracket x)) hπ.le) hH
    _ = _ := by ring

/-- An amplitude is absolutely integrable against a bounded function, at every point. -/
theorem FixedRowsAmp.integrable {q : Space → Space → ℂ} {C : ℝ} (hq : FixedRowsAmp C q)
    {f : Space → ℂ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) (x : Space) :
    Integrable fun z ↦ q z (x - (1 / 2 : ℝ) • z) * f (x - z) := by
  refine ((integrable_fixedRows_weight.const_mul C).mul_const B).mono'
    ((hq.measurable_kernel hf).comp measurable_prodMk_left).aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  rw [norm_mul]
  refine mul_le_mul ((hq.norm_le _ _).trans (mul_le_mul_of_nonneg_left ?_ hq.nonneg)) (hB _)
    (norm_nonneg _) (mul_nonneg hq.nonneg (fixedRows_inv_nonneg z 4))
  simpa only [pow_zero, one_mul] using fixedRows_weight_le (z := z) (k := 0) (by norm_num)

theorem fixedRows_op_amp_add {q r : Space → Space → ℂ} {C D : ℝ} (hq : FixedRowsAmp C q)
    (hr : FixedRowsAmp D r) {f : Space → ℂ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B)
    (x : Space) : weylFourierOp volume (fun z ξ ↦ q z ξ + r z ξ) f x =
      weylFourierOp volume q f x + weylFourierOp volume r f x := by
  refine Eq.trans ?_ (integral_add (hq.integrable hf hB x) (hr.integrable hf hB x))
  exact integral_congr_ae (.of_forall fun z ↦ add_mul _ _ _)

theorem fixedRows_op_amp_sub {q r : Space → Space → ℂ} {C D : ℝ} (hq : FixedRowsAmp C q)
    (hr : FixedRowsAmp D r) {f : Space → ℂ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B)
    (x : Space) : weylFourierOp volume (fun z ξ ↦ q z ξ - r z ξ) f x =
      weylFourierOp volume q f x - weylFourierOp volume r f x := by
  refine Eq.trans ?_ (integral_sub (hq.integrable hf hB x) (hr.integrable hf hB x))
  exact integral_congr_ae (.of_forall fun z ↦ sub_mul _ _ _)

namespace FixedRowsAmp

variable {q r : Space → Space → ℂ} {C D : ℝ}

theorem add (hq : FixedRowsAmp C q) (hr : FixedRowsAmp D r) :
    FixedRowsAmp (C + D) fun z ξ ↦ q z ξ + r z ξ :=
  ⟨hq.measurable.add hr.measurable, fun z ξ ↦ (norm_add_le _ _).trans
    ((add_le_add (hq.norm_le z ξ) (hr.norm_le z ξ)).trans_eq (add_mul _ _ _).symm)⟩

theorem sum {ι : Type*} (s : Finset ι) {Q : ι → Space → Space → ℂ} {A : ι → ℝ}
    (h : ∀ i ∈ s, FixedRowsAmp (A i) (Q i)) :
    FixedRowsAmp (∑ i ∈ s, A i) fun z ξ ↦ ∑ i ∈ s, Q i z ξ :=
  ⟨Finset.measurable_fun_sum s fun i hi ↦ (h i hi).measurable, fun z ξ ↦ by
    rw [Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ (h i hi).norm_le z ξ)⟩

theorem dir (hq : FixedRowsAmp C q) (i : Fin 3) : FixedRowsAmp C (fixedRowsDir i q) := by
  refine ⟨(Complex.measurable_ofReal.comp ((((measurable_fixedRows_coordinate i).comp
    measurable_snd).const_mul _).div (measurable_fixedRows_bracket.comp measurable_snd))).mul
      hq.measurable, fun z ξ ↦ ?_⟩
  have h : |2 * Real.pi * ξ i / Λ ξ| ≤ 1 := by
    rw [abs_div, abs_of_pos (fixedRows_bracket_pos ξ), div_le_one (fixedRows_bracket_pos ξ)]
    exact fixedRows_coordinate_le ξ i
  rw [fixedRowsDir, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) h).trans (hq.norm_le z ξ)

end FixedRowsAmp

theorem fixedRows_op_amp_sum {ι : Type*} (s : Finset ι) {Q : ι → Space → Space → ℂ} {A : ι → ℝ}
    (h : ∀ i ∈ s, FixedRowsAmp (A i) (Q i)) {f : Space → ℂ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, ‖f x‖ ≤ B) (x : Space) : weylFourierOp volume (fun z ξ ↦ ∑ i ∈ s, Q i z ξ) f x =
      ∑ i ∈ s, weylFourierOp volume (Q i) f x := by
  refine Eq.trans ?_ (integral_finsetSum s fun i hi ↦ (h i hi).integrable hf hB x)
  exact integral_congr_ae (.of_forall fun z ↦ Finset.sum_mul _ _ _)

namespace FixedRowsSym

variable {q : Space → Space → ℂ} {C C₀ H c₁ c₂ η : ℝ}

/-- The amplitude multiplied by `2 π H ξ_i`, with a bound proportional to a bound of the amplitude. -/
theorem freq_amp (hq : FixedRowsSym C H c₁ c₂ q) (hq₀ : FixedRowsAmp C₀ q) (hH : 0 ≤ H)
    (hc₂ : 0 ≤ c₂) (i : Fin 3) : FixedRowsAmp (2 * Real.pi * c₂ * C₀) (fixedRowsFreq H i q) := by
  refine ⟨(Complex.measurable_ofReal.comp ((((measurable_fixedRows_coordinate i).comp
    measurable_snd).const_mul _).const_mul H)).mul hq.measurable, fun z ξ ↦ ?_⟩
  have hπ := Real.two_pi_pos
  have hC := hq₀.nonneg
  by_cases h : q z ξ = 0
  · rw [fixedRowsFreq, h, mul_zero, norm_zero]
    exact mul_nonneg (by positivity) (fixedRows_inv_nonneg z 8)
  · rw [fixedRowsFreq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ 2 * Real.pi * c₂ * (C₀ * (J z ^ (8 : ℕ))⁻¹) := mul_le_mul ((fixedRows_freq_le hH ξ i).trans
        (mul_le_mul_of_nonneg_left (hq.support z ξ h).2 hπ.le)) (hq₀.norm_le z ξ) (norm_nonneg _)
        (by positivity)
      _ = _ := by ring

/-- The amplitude multiplied by `2 π H ξ_i` is localized and Lipschitz with constant of size `H`. -/
theorem freq (hq : FixedRowsSym C H c₁ c₂ q) (hH : 0 ≤ H) (hc₂ : 0 ≤ c₂) (i : Fin 3) :
    FixedRowsSym (2 * Real.pi * (c₂ + 1) * C) H c₁ c₂ (fixedRowsFreq H i q) := by
  have hπ := Real.two_pi_pos
  have hC := hq.nonneg
  have hamp := (hq.freq_amp hq.toFixedRowsAmp hH hc₂ i).mono
    (show 2 * Real.pi * c₂ * C ≤ 2 * Real.pi * (c₂ + 1) * C from
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hπ.le) hC)
  refine ⟨hamp, fun z ξ η ↦ ?_, fun z ξ h ↦ hq.support z ξ fun h₀ ↦ h (by
    rw [fixedRowsFreq, h₀, mul_zero])⟩
  have hw := fixedRows_inv_nonneg z 8
  have hl := hq.lipschitz z ξ η
  have hn := norm_nonneg (ξ - η)
  have hfreq (x : Space) (hx : q z x ≠ 0) : |H * (2 * Real.pi * x i)| ≤ 2 * Real.pi * c₂ :=
    (fixedRows_freq_le hH x i).trans (mul_le_mul_of_nonneg_left (hq.support z x hx).2 hπ.le)
  have hbound (x : Space) (hx : q z x ≠ 0) : |H * (2 * Real.pi * x i)| * ‖q z ξ - q z η‖ ≤
      2 * Real.pi * c₂ * (C * H * ‖ξ - η‖ * (J z ^ (8 : ℕ))⁻¹) :=
    mul_le_mul (hfreq x hx) hl (norm_nonneg _) (by positivity)
  have hle : 2 * Real.pi * c₂ * (C * H * ‖ξ - η‖ * (J z ^ (8 : ℕ))⁻¹) +
      2 * Real.pi * (H * ‖ξ - η‖) * (C * (J z ^ (8 : ℕ))⁻¹) =
      2 * Real.pi * (c₂ + 1) * C * H * ‖ξ - η‖ * (J z ^ (8 : ℕ))⁻¹ := by ring
  rw [← hle]
  by_cases h : q z ξ = 0
  · by_cases h' : q z η = 0
    · rw [fixedRowsFreq, fixedRowsFreq, h, h', mul_zero, mul_zero, sub_zero, norm_zero]
      positivity
    · have e : fixedRowsFreq H i q z ξ - fixedRowsFreq H i q z η =
          ((H * (2 * Real.pi * η i) : ℝ) : ℂ) * (q z ξ - q z η) := by
        rw [fixedRowsFreq, fixedRowsFreq, h]
        ring
      rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (hbound η h').trans (le_add_of_nonneg_right (by positivity))
  · have e : fixedRowsFreq H i q z ξ - fixedRowsFreq H i q z η =
        ((H * (2 * Real.pi * ξ i) : ℝ) : ℂ) * (q z ξ - q z η) +
          ((2 * Real.pi * (H * (ξ - η) i) : ℝ) : ℂ) * q z η := by
      rw [fixedRowsFreq, fixedRowsFreq, PiLp.sub_apply]
      push_cast
      ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact hbound ξ h
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hπ, abs_mul,
        abs_of_nonneg hH]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (PiLp.norm_apply_le (ξ - η) i) hH) hπ.le) (hq.norm_le z η) (norm_nonneg _) (by positivity)

/-- The action on the cutoff times a derivative of a field. -/
theorem op_freq_cutoff (hq : FixedRowsSym C H c₁ c₂ q) (hH : 0 ≤ H) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hc₁ : 4 * η ≤ c₁) (hc₂ : 0 ≤ c₂) (i : Fin 3) {f g : Space → ℂ} (hf : Measurable f)
    (hgm : Measurable g)
    (hg : ∀ x, g x = ((H * carrierP σ₁ (H / η) x * (2 * Real.pi * x i) : ℝ) : ℂ) * f x) {a b : ℝ}
    (ha : FixedRowsLe f a) (hb : FixedRowsLe g b) :
    FixedRowsLe (fun x ↦ weylFourierOp volume q g x -
      weylFourierOp volume (fixedRowsFreq H i q) f x)
      (fixedRowsMass * (C * (8 * Real.pi / c₁ + Real.pi) * H) * a) := by
  have hc : 0 < c₁ := by linarith
  have hπ := Real.pi_pos
  have hC := hq.nonneg
  refine fixedRows_kernel_sub hq.toFixedRowsAmp (hq.freq hH hc₂ i).toFixedRowsAmp (F := f)
    (n := fun _ ↦ 1) hg (fun x ↦ (one_mul _).symm) hgm hf hb ha ha (by positivity) fun z ξ ↦ ?_
  by_cases h : q z ξ = 0
  · rw [fixedRowsFreq, h, zero_mul, mul_zero, zero_mul, sub_zero, norm_zero]
    exact mul_nonneg (by positivity) (fixedRows_inv_nonneg z 4)
  have hz := japaneseBracket_pos z
  have hP := fixedRows_cutoff_mem H η (ξ - (1 / 2 : ℝ) • z)
  have e : q z ξ * ((H * carrierP σ₁ (H / η) (ξ - (1 / 2 : ℝ) • z) *
      (2 * Real.pi * (ξ - (1 / 2 : ℝ) • z) i) : ℝ) : ℂ) - fixedRowsFreq H i q z ξ * 1 =
      q z ξ * ((H * (2 * Real.pi * (ξ - (1 / 2 : ℝ) • z) i) *
        (carrierP σ₁ (H / η) (ξ - (1 / 2 : ℝ) • z) - 1) - Real.pi * (H * z i) : ℝ) : ℂ) := by
    rw [fixedRowsFreq]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    push_cast
    ring
  have h₁ : |H * (2 * Real.pi * (ξ - (1 / 2 : ℝ) • z) i) *
      (carrierP σ₁ (H / η) (ξ - (1 / 2 : ℝ) • z) - 1)| ≤ 8 * Real.pi / c₁ * (H * J z) := by
    by_cases hp : carrierP σ₁ (H / η) (ξ - (1 / 2 : ℝ) • z) = 1
    · rw [hp, sub_self, mul_zero, abs_zero]
      positivity
    have h₂ := fixedRows_mid_cutoff hH hη hc₁ (hq.support z ξ h).1 hp
    have h₃ : |H * (2 * Real.pi * (ξ - (1 / 2 : ℝ) • z) i)| ≤ 4 * Real.pi := by
      refine (fixedRows_freq_le hH _ i).trans ?_
      have := fixedRows_cutoff_ne_one hη hp
      nlinarith
    have h₄ : |carrierP σ₁ (H / η) (ξ - (1 / 2 : ℝ) • z) - 1| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hP.1, hP.2]
    rw [abs_mul]
    calc
      _ ≤ 4 * Real.pi * 1 := mul_le_mul h₃ h₄ (abs_nonneg _) (by positivity)
      _ ≤ 4 * Real.pi * (2 / c₁ * (H * J z)) := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = _ := by ring
  have h₂ : |Real.pi * (H * z i)| ≤ Real.pi * (H * J z) := by
    rw [abs_mul, abs_mul, abs_of_pos hπ, abs_of_nonneg hH]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le z i).trans
      (norm_le_japaneseBracket z)) hH) hπ.le
  have hw := fixedRows_weight_le (z := z) (k := 1) (by norm_num)
  rw [pow_one] at hw
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ C * (J z ^ (8 : ℕ))⁻¹ * (8 * Real.pi / c₁ * (H * J z) + Real.pi * (H * J z)) :=
      mul_le_mul (hq.norm_le z ξ) ((abs_sub _ _).trans (add_le_add h₁ h₂)) (abs_nonneg _)
        (mul_nonneg hC (fixedRows_inv_nonneg z 8))
    _ = C * (8 * Real.pi / c₁ + Real.pi) * H * (J z * (J z ^ (8 : ℕ))⁻¹) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hw (by positivity)

/-- The action on a derivative, compared with the action on the bracket. -/
theorem op_direction (hq : FixedRowsSym C H c₁ c₂ q) (hH : 0 ≤ H) (hc : 0 < c₁) (i : Fin 3)
    {u : Space → ℂ} (hu : Measurable u) {a : ℝ} (ha : FixedRowsLe (fun x ↦ (Λ x : ℂ) * u x) a) :
    FixedRowsLe (fun x ↦ weylFourierOp volume q (fun y ↦ ((2 * Real.pi * y i : ℝ) : ℂ) * u y) x -
      weylFourierOp volume (fixedRowsDir i q) (fun y ↦ (Λ y : ℂ) * u y) x)
      (fixedRowsMass * (C * (2 * Real.pi / c₁) * H) * a) := by
  have hC := hq.nonneg
  have hπ := Real.pi_pos
  have hm : Measurable fun y : Space ↦ ((2 * Real.pi * y i : ℝ) : ℂ) * u y :=
    (Complex.measurable_ofReal.comp ((measurable_fixedRows_coordinate i).const_mul _)).mul hu
  have hm' : Measurable fun y : Space ↦ (Λ y : ℂ) * u y :=
    (Complex.measurable_ofReal.comp measurable_fixedRows_bracket).mul hu
  have hb : FixedRowsLe (fun y : Space ↦ ((2 * Real.pi * y i : ℝ) : ℂ) * u y) (1 * a) := by
    refine ha.of_norm_le hm.aestronglyMeasurable zero_le_one fun x ↦ ?_
    rw [one_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (fixedRows_bracket_pos x).le, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (fixedRows_coordinate_le x i) (norm_nonneg _)
  refine fixedRows_kernel_sub hq.toFixedRowsAmp (hq.toFixedRowsAmp.dir i)
    (F := fun y ↦ (Λ y : ℂ) * u y) (m := fun x ↦ ((2 * Real.pi * x i / Λ x : ℝ) : ℂ))
    (n := fun _ ↦ 1) (fun x ↦ ?_) (fun x ↦ (one_mul _).symm) hm hm' hb ha ha (by positivity)
    fun z ξ ↦ ?_
  · have := Complex.ofReal_ne_zero.mpr (fixedRows_bracket_pos x).ne'
    push_cast
    field_simp
  by_cases h : q z ξ = 0
  · rw [fixedRowsDir, h, zero_mul, mul_zero, zero_mul, sub_zero, norm_zero]
    exact mul_nonneg (by positivity) (fixedRows_inv_nonneg z 4)
  have e : q z ξ * ((2 * Real.pi * (ξ - (1 / 2 : ℝ) • z) i / Λ (ξ - (1 / 2 : ℝ) • z) : ℝ) : ℂ) -
      fixedRowsDir i q z ξ * 1 = q z ξ * ((2 * Real.pi * (ξ - (1 / 2 : ℝ) • z) i /
        Λ (ξ - (1 / 2 : ℝ) • z) - 2 * Real.pi * ξ i / Λ ξ : ℝ) : ℂ) := by
    rw [fixedRowsDir, Complex.ofReal_sub]
    ring
  have hw := fixedRows_weight_le (z := z) (k := 1) (by norm_num)
  rw [pow_one] at hw
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ C * (J z ^ (8 : ℕ))⁻¹ * (2 * Real.pi / c₁ * (H * J z)) :=
      mul_le_mul (hq.norm_le z ξ) (fixedRows_mid_direction hH hc (hq.support z ξ h).1 i)
        (abs_nonneg _) (mul_nonneg hC (fixedRows_inv_nonneg z 8))
    _ = C * (2 * Real.pi / c₁) * H * (J z * (J z ^ (8 : ℕ))⁻¹) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hw (by positivity)

end FixedRowsSym

end NLW

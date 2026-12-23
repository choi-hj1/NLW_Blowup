module

public import NLW.Acoustic.VanishCloseFixedRowsDivergence

import NLW.Scalar.LevelAdjointNormComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The second row on a fixed time slice

Lemma 8.8. The second component of the positive system is `Π₁ D w`. On a time slice its rate,
multiplied by the scale `H`, consists of the divergence form of the metric, the drift of `D w`, and
the potential of size `H⁻²` on `w`. Under a localized symbol it is, up to small errors in `L²`,
minus the smooth quadratic form and minus the potential over the frequency, applied to the first
component, minus `H` times the drift of the second component.

* `fixedRows_potential_le`: the potential term.
* `exists_fixedRows_second_line`: the second row.
-/

public section

noncomputable section

open Function MeasureTheory

namespace NLW

local notation "J" => japaneseBracket
local notation "Λ" => (scalarBracketFrequency : Space → ℝ)
local notation "σ₁" => (fun t : ℝ ↦ Real.smoothTransition (t - 1))
local notation "R[" H "]" => fun x : Space ↦ carrierR H (adjointAngularFrequency x)

/-- Lemma 8.8: the potential of size `H⁻²` acts through the reciprocal of the frequency. -/
theorem fixedRows_potential_le {η C C₁ c₁ c₂ H : ℝ} (hη : 0 < η) (hc₁ : 4 * η ≤ c₁) (hC₁ : 0 ≤ C₁)
    (hH : 0 < H) {q r : Space → Space → ℂ} (hq : FixedRowsSym C H c₁ c₂ q) (hr : FixedRowsAmp C r)
    (h : ∀ z ξ, ‖q z ξ * (((H * Λ ξ)⁻¹ : ℝ) : ℂ) - r z ξ‖ ≤ C₁ * H * (J z ^ (8 : ℕ))⁻¹)
    {u : Space → ℂ} (hu : Measurable u) {a : ℝ} (ha : FixedRowsLe (fun x ↦ (Λ x : ℂ) * u x) a) :
    FixedRowsLe (fun y ↦ ((H⁻¹ * carrierP σ₁ (H / η) y : ℝ) : ℂ) * u y) (η⁻¹ * a) ∧
      FixedRowsLe (fun x ↦
        weylFourierOp volume q (fun y ↦ ((H⁻¹ * carrierP σ₁ (H / η) y : ℝ) : ℂ) * u y) x -
          weylFourierOp volume r (fun y ↦ (Λ y : ℂ) * u y) x)
        (fixedRowsMass * ((C * (Real.pi / (η * c₁) + 2 / (η * c₁)) + C₁) * H) * a) := by
  have hc : 0 < c₁ := by linarith
  have hπ := Real.pi_pos
  have hC := hq.nonneg
  have hgm : Measurable fun y ↦ ((H⁻¹ * carrierP σ₁ (H / η) y : ℝ) : ℂ) * u y :=
    (Complex.measurable_ofReal.comp ((measurable_fixedRows_cutoff H η).const_mul _)).mul hu
  have hum : Measurable fun x ↦ (Λ x : ℂ) * u x :=
    (Complex.measurable_ofReal.comp measurable_fixedRows_bracket).mul hu
  have he (x : Space) : ((H⁻¹ * carrierP σ₁ (H / η) x : ℝ) : ℂ) * u x =
      ((carrierP σ₁ (H / η) x * (H * Λ x)⁻¹ : ℝ) : ℂ) * ((Λ x : ℂ) * u x) := by
    have h₁ := (fixedRows_bracket_pos x).ne'
    have h₂ : H⁻¹ * carrierP σ₁ (H / η) x = carrierP σ₁ (H / η) x * (H * Λ x)⁻¹ * Λ x := by
      field_simp
    rw [h₂]
    push_cast
    ring
  have hP (x : Space) : |carrierP σ₁ (H / η) x * (H * Λ x)⁻¹| ≤ η⁻¹ := by
    have hP := fixedRows_cutoff_mem H η x
    have hl := mul_pos hH (fixedRows_bracket_pos x)
    rw [abs_of_nonneg (mul_nonneg hP.1 (inv_nonneg.mpr hl.le))]
    by_cases h₀ : carrierP σ₁ (H / η) x = 0
    · rw [h₀, zero_mul]
      positivity
    · have hx : η ≤ H * Λ x := (fixedRows_cutoff_ne_zero hη h₀).trans
        (mul_le_mul_of_nonneg_left (japaneseBracket_le_scalarBracketFrequency _) hH.le)
      exact (mul_le_mul hP.2 (inv_anti₀ hη hx) (inv_nonneg.mpr hl.le)
        zero_le_one).trans_eq (one_mul _)
  have hg : FixedRowsLe (fun y ↦ ((H⁻¹ * carrierP σ₁ (H / η) y : ℝ) : ℂ) * u y) (η⁻¹ * a) := by
    refine ha.of_norm_le hgm.aestronglyMeasurable (by positivity) fun x ↦ ?_
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hP x) (norm_nonneg _)
  refine ⟨hg, fixedRows_kernel_sub hq.toFixedRowsAmp hr (F := fun y ↦ (Λ y : ℂ) * u y)
    (n := fun _ ↦ 1) he (fun x ↦ (one_mul _).symm) hgm hum hg ha ha (by positivity) fun z ξ ↦ ?_⟩
  have hw₁ := fixedRows_weight_le (z := z) (k := 1) (by norm_num)
  have hw₀ := fixedRows_weight_le (z := z) (k := 0) (by norm_num)
  rw [pow_one] at hw₁
  rw [pow_zero, one_mul] at hw₀
  have hz := japaneseBracket_pos z
  have hw := fixedRows_inv_nonneg z 8
  have e : q z ξ * ((carrierP σ₁ (H / η) (ξ - (1 / 2 : ℝ) • z) *
      (H * Λ (ξ - (1 / 2 : ℝ) • z))⁻¹ : ℝ) : ℂ) - r z ξ * 1 =
      q z ξ * ((carrierP σ₁ (H / η) (ξ - (1 / 2 : ℝ) • z) * (H * Λ (ξ - (1 / 2 : ℝ) • z))⁻¹ -
        (H * Λ ξ)⁻¹ : ℝ) : ℂ) + (q z ξ * (((H * Λ ξ)⁻¹ : ℝ) : ℂ) - r z ξ) := by
    rw [Complex.ofReal_sub]
    ring
  have h₁ : ‖q z ξ * ((carrierP σ₁ (H / η) (ξ - (1 / 2 : ℝ) • z) *
      (H * Λ (ξ - (1 / 2 : ℝ) • z))⁻¹ - (H * Λ ξ)⁻¹ : ℝ) : ℂ)‖ ≤
      C * (Real.pi / (η * c₁) + 2 / (η * c₁)) * H * (J z ^ (4 : ℕ))⁻¹ := by
    by_cases h₀ : q z ξ = 0
    · rw [h₀, zero_mul, norm_zero]
      exact mul_nonneg (by positivity) (fixedRows_inv_nonneg z 4)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ C * (J z ^ (8 : ℕ))⁻¹ * ((Real.pi / (η * c₁) + 2 / (η * c₁)) * (H * J z)) :=
        mul_le_mul (hq.norm_le z ξ) (fixedRows_mid_inverse hH.le hη hc₁ (hq.support z ξ h₀).1)
          (abs_nonneg _) (mul_nonneg hC hw)
      _ = C * (Real.pi / (η * c₁) + 2 / (η * c₁)) * H * (J z * (J z ^ (8 : ℕ))⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hw₁ (by positivity)
  rw [e]
  calc
    _ ≤ C * (Real.pi / (η * c₁) + 2 / (η * c₁)) * H * (J z ^ (4 : ℕ))⁻¹ +
        C₁ * H * (J z ^ (4 : ℕ))⁻¹ := (norm_add_le _ _).trans
      (add_le_add h₁ ((h z ξ).trans (mul_le_mul_of_nonneg_left hw₀ (by positivity))))
    _ = _ := by ring

/-- Lemma 8.8: the second row on a time slice. The distance `e` of the actual metric from the smooth
one enters with the bound `C₀` of the localized symbol. -/
theorem exists_fixedRows_second_line {η C C₁ D V₁ c₁ c₂ : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1)
    (hc₁ : 4 * η ≤ c₁) (hc₂ : 0 ≤ c₂) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hD : 0 ≤ D) (hV₁ : 0 ≤ V₁) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {H : ℝ}, 0 < H → H ≤ 1 → ∀ {q r s k : Space → Space → ℂ}
      {p p' : Fin 3 → Fin 3 → Space → ℂ} {m : Fin 3 → Fin 3 → Space → Space → ℂ},
      FixedRowsMetric C C₁ H c₁ c₂ q r p' m → FixedRowsAmp C s → FixedRowsDrift D k →
      (∀ z ξ, ‖q z ξ * (((H * Λ ξ)⁻¹ : ℝ) : ℂ) - s z ξ‖ ≤ C₁ * H * (J z ^ (8 : ℕ))⁻¹) →
      ∀ {C₀ e V₀ : ℝ}, FixedRowsAmp C₀ q → e ≤ 1 → |V₀| ≤ V₁ →
      (∀ i j, FixedRowsAmp e fun z _ ↦ p i j z - p' i j z) →
      ∀ {u Y : Space → ℂ}, Measurable u → Measurable Y → ∀ {B a₁ a₂ : ℝ},
        (∀ x, J x ^ 4 * ‖(Λ x : ℂ) * u x‖ ≤ B) → (∀ x, J x ^ 4 * ‖Y x‖ ≤ B) →
        FixedRowsLe (fun x ↦ (Λ x : ℂ) * u x) a₁ → FixedRowsLe (fun x ↦ (R[H] x : ℂ) * Y x) a₂ →
        FixedRowsLe (fun x ↦
          weylFourierOp volume q (fun y ↦ ((H * carrierP σ₁ (H / η) y : ℝ) : ℂ) *
              (-(∑ i, ((2 * Real.pi * y i : ℝ) : ℂ) * fixedRowsFlux p u i y) -
                weylFourierOp volume k Y y) -
              ((H⁻¹ * V₀ * carrierP σ₁ (H / η) y : ℝ) : ℂ) * u y) x +
            weylFourierOp volume r (fun y ↦ (Λ y : ℂ) * u y) x +
            (V₀ : ℂ) * weylFourierOp volume s (fun y ↦ (Λ y : ℂ) * u y) x +
            (H : ℂ) * weylFourierOp volume q
              (weylFourierOp volume k fun y ↦ (carrierP σ₁ (H / η) y : ℂ) * Y y) x)
          ((K * H + 9 * (fixedRowsMass * (2 * Real.pi * c₂) * fixedRowsMass) * (C₀ * e)) *
            (a₁ + a₂)) := by
  have hc : 0 < c₁ := by linarith
  have hπ := Real.pi_pos
  have hM := fixedRowsMass_nonneg
  obtain ⟨K₁, hK₁, hdiv⟩ := exists_fixedRows_divergence hη hη₁ hc₁ hc₂ hC hC₁
  obtain ⟨K₂, hK₂, hcut⟩ := exists_fixedRows_cutoff_commutator hη hη₁
  let K₃ := V₁ * (fixedRowsMass * (C * (Real.pi / (η * c₁) + 2 / (η * c₁)) + C₁))
  have hK₃ : 0 ≤ K₃ := by positivity
  let K₄ := fixedRowsMass * C * (K₂ * D)
  have hK₄ : 0 ≤ K₄ := by positivity
  refine ⟨K₁ + K₃ + K₄, by positivity, ?_⟩
  intro H hH hH₁ q r s k p p' m h hs hk hd C₀ e V₀ hq₀ he₁ hV₀ hp u Y hu hY B a₁ a₂ hBu hBY ha₁ ha₂
  have hJ₁ (x : Space) := one_le_japaneseBracket x
  have hq := h.sym.toFixedRowsAmp
  have hPm : Measurable fun x : Space ↦ (carrierP σ₁ (H / η) x : ℂ) :=
    Complex.measurable_ofReal.comp (measurable_fixedRows_cutoff H η)
  have hB₁ (x : Space) : J x * ‖Y x‖ ≤ B := by
    refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans (hBY x)
    simpa only [pow_one] using pow_le_pow_right₀ (hJ₁ x) (show 1 ≤ 4 by norm_num)
  have hPn (x : Space) : ‖(carrierP σ₁ (H / η) x : ℂ) * Y x‖ ≤ ‖Y x‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (fixedRows_cutoff_mem H η x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (fixedRows_cutoff_mem H η x).2
  -- the terms
  let S (y : Space) : ℂ := (carrierP σ₁ (H / η) y : ℂ) * Y y
  have hSm : Measurable S := hPm.mul hY
  obtain ⟨b, hb⟩ := exists_fixedRowsLe_bracket hSm (B := B) fun x ↦ (mul_le_mul_of_nonneg_left
    (hPn x) (pow_nonneg (japaneseBracket_pos x).le _)).trans (hBY x)
  let G₁ (y : Space) : ℂ := ((H * carrierP σ₁ (H / η) y : ℝ) : ℂ) *
    ∑ i, ((2 * Real.pi * y i : ℝ) : ℂ) * fixedRowsFlux p u i y
  let T : Space → ℂ := weylFourierOp volume k S
  have hTm : Measurable T := measurable_fixedRows_op hk.measurable hSm
  have hT := hk.op_le hSm hb
  let E (y : Space) : ℂ := (H : ℂ) * ((carrierP σ₁ (H / η) y : ℂ) * weylFourierOp volume k Y y - T y)
  have hEm : Measurable E :=
    ((hPm.mul (measurable_fixedRows_op hk.measurable hY)).sub hTm).const_mul _
  have hE : FixedRowsLe E (K₂ * D * H * a₂) := hcut hk hH hH₁ hY hB₁ ha₂
  let G₃ (y : Space) : ℂ := ((H⁻¹ * carrierP σ₁ (H / η) y : ℝ) : ℂ) * u y
  have hG₃m : Measurable G₃ :=
    (Complex.measurable_ofReal.comp ((measurable_fixedRows_cutoff H η).const_mul _)).mul hu
  obtain ⟨hG₃, h₃⟩ := fixedRows_potential_le hη hc₁ hC₁ hH h.sym hs hd hu ha₁
  have h₁ := hdiv hH h hq₀ he₁ hp hu hBu ha₁
  -- the metric term is square integrable
  have hpC (i j : Fin 3) : FixedRowsAmp (C + 1) fun z _ ↦ p i j z := by
    have h₁ := ((h.pot i j).add (hp i j)).mono (add_le_add_right he₁ C)
    simpa only [add_sub_cancel] using h₁
  have hflux (i : Fin 3) := measurable_fixedRowsFlux hpC hu i
  have hG₁m : Measurable G₁ := (Complex.measurable_ofReal.comp
    ((measurable_fixedRows_cutoff H η).const_mul H)).mul (Finset.measurable_fun_sum _ fun i _ ↦
      (Complex.measurable_ofReal.comp ((measurable_fixedRows_coordinate i).const_mul _)).mul (hflux i))
  choose β hβ using fun i ↦ exists_fixedRowsFlux_bracket_le hpC hu hBu i
  have hG₁ : ∃ g, FixedRowsLe G₁ g := by
    have hi (i : Fin 3) : FixedRowsLe (fun y ↦ ((H * carrierP σ₁ (H / η) y : ℝ) : ℂ) *
        (((2 * Real.pi * y i : ℝ) : ℂ) * fixedRowsFlux p u i y)) (2 * Real.pi * β i) := by
      have hm : Measurable fun y : Space ↦ ((H * carrierP σ₁ (H / η) y : ℝ) : ℂ) *
          (((2 * Real.pi * y i : ℝ) : ℂ) * fixedRowsFlux p u i y) :=
        (Complex.measurable_ofReal.comp ((measurable_fixedRows_cutoff H η).const_mul H)).mul
          ((Complex.measurable_ofReal.comp ((measurable_fixedRows_coordinate i).const_mul _)).mul
            (hflux i))
      refine (hβ i).of_norm_le hm.aestronglyMeasurable (by positivity) fun x ↦ ?_
      have hP := fixedRows_cutoff_mem H η x
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg hH.le hP.1), Real.norm_of_nonneg (japaneseBracket_pos x).le,
        Real.norm_eq_abs]
      have h₁ : H * carrierP σ₁ (H / η) x ≤ 1 := (mul_le_of_le_one_right hH.le hP.2).trans hH₁
      have h₂ := (fixedRows_coordinate_le x i).trans (fixedRows_bracket_le_two_pi x)
      calc
        _ ≤ |2 * Real.pi * x i| * ‖fixedRowsFlux p u i x‖ :=
          mul_le_of_le_one_left (by positivity) h₁
        _ ≤ 2 * Real.pi * J x * ‖fixedRowsFlux p u i x‖ :=
          mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)
        _ = _ := by ring
    refine ⟨_, (FixedRowsLe.sum Finset.univ fun i _ ↦ hi i).congr (.of_forall fun y ↦ ?_)⟩
    exact (Finset.mul_sum _ _ _).symm
  obtain ⟨g, hG₁⟩ := hG₁
  -- the errors
  have h₂ := (hq.op_le hEm hE).2
  have h₃' := h₃.const_mul (V₀ : ℂ)
  have hTH := hT.const_mul (H : ℂ)
  have hHTm : Measurable fun y ↦ (H : ℂ) * T y := hTm.const_mul _
  have hV₃ := hG₃.const_mul (V₀ : ℂ)
  have hV₃m : Measurable fun y ↦ (V₀ : ℂ) * G₃ y := hG₃m.const_mul _
  have hX₁ : Measurable fun y ↦ (H : ℂ) * T y + E y := hHTm.add hEm
  have hX₂ : Measurable fun y ↦ (H : ℂ) * T y + E y + (V₀ : ℂ) * G₃ y := hX₁.add hV₃m
  have s₁ := hq.op_add hG₁m hX₂ hG₁ ((hTH.add hE).add hV₃)
  have s₂ := hq.op_add hX₁ hV₃m (hTH.add hE) hV₃
  have s₃ := hq.op_add hHTm hEm hTH hE
  have ha₁₀ := ha₁.nonneg
  have ha₂₀ := ha₂.nonneg
  have hC₀ := hq₀.nonneg
  have he₀ := (hp 0 0).nonneg
  have hbound : K₁ * H * a₁ + 9 * (fixedRowsMass * (2 * Real.pi * c₂) * fixedRowsMass) *
      (C₀ * e) * a₁ + fixedRowsMass * C * (K₂ * D * H * a₂) + ‖(V₀ : ℂ)‖ *
        (fixedRowsMass * ((C * (Real.pi / (η * c₁) + 2 / (η * c₁)) + C₁) * H) * a₁) ≤
      ((K₁ + K₃ + K₄) * H + 9 * (fixedRowsMass * (2 * Real.pi * c₂) * fixedRowsMass) * (C₀ * e)) *
        (a₁ + a₂) := by
    have hv : ‖(V₀ : ℂ)‖ * (fixedRowsMass *
        ((C * (Real.pi / (η * c₁) + 2 / (η * c₁)) + C₁) * H) * a₁) ≤ K₃ * H * a₁ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_right hV₀ (by positivity)).trans_eq ?_
      simp only [K₃]
      ring
    have p₁ : 0 ≤ (K₂ * D * H * a₂) := by positivity
    have p₂ : 0 ≤ 9 * (fixedRowsMass * (2 * Real.pi * c₂) * fixedRowsMass) * (C₀ * e) * a₂ := by
      positivity
    have p₃ : 0 ≤ (K₁ + K₃) * H * a₂ + K₄ * H * a₁ := by positivity
    calc
      _ ≤ K₁ * H * a₁ + 9 * (fixedRowsMass * (2 * Real.pi * c₂) * fixedRowsMass) * (C₀ * e) * a₁ +
          K₄ * H * a₂ + K₃ * H * a₁ := by
        refine add_le_add (add_le_add le_rfl (le_of_eq ?_)) hv
        simp only [K₄]
        ring
      _ ≤ _ + ((K₁ + K₃) * H * a₂ + K₄ * H * a₁ +
          9 * (fixedRowsMass * (2 * Real.pi * c₂) * fixedRowsMass) * (C₀ * e) * a₂) :=
        le_add_of_nonneg_right (add_nonneg p₃ p₂)
      _ = _ := by ring
  refine ((((h₁.add h₂).add h₃').neg).mono hbound).congr ?_
  filter_upwards [s₁, s₂, s₃] with x hx₁ hx₂ hx₃
  have e₁ : (fun y ↦ ((H * carrierP σ₁ (H / η) y : ℝ) : ℂ) *
      (-(∑ i, ((2 * Real.pi * y i : ℝ) : ℂ) * fixedRowsFlux p u i y) - weylFourierOp volume k Y y) -
        ((H⁻¹ * V₀ * carrierP σ₁ (H / η) y : ℝ) : ℂ) * u y) =
      fun y ↦ (-1 : ℂ) * (G₁ y + ((H : ℂ) * T y + E y + (V₀ : ℂ) * G₃ y)) := by
    funext y
    simp only [G₁, E, G₃]
    push_cast
    ring
  rw [e₁, fixedRows_op_const_mul q (-1), hx₁, hx₂, hx₃, fixedRows_op_const_mul q H T,
    fixedRows_op_const_mul q V₀ G₃]
  change -(weylFourierOp volume q G₁ x - _ + weylFourierOp volume q E x +
    (V₀ : ℂ) * (weylFourierOp volume q G₃ x - _)) = _ + _ + _ + (H : ℂ) * weylFourierOp volume q T x
  ring

end NLW

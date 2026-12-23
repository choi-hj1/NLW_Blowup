module

public import NLW.Acoustic.VanishCloseFixedRowsFrequency
public import NLW.Acoustic.VanishCloseFixedRowsFirst

import NLW.Scalar.LevelAdjointNormComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The metric term of the second row on a fixed time slice

Lemma 8.8: the divergence form `-∇ · g ∇ w` of the actual metric, multiplied by the scale and cut
off by `Π₁`, under a localized symbol. The metric is `1 + h`, where `h` has the matrix Fourier
transform `p`. It is compared with a smooth metric `1 + h'`, with Fourier transform `p'`, whose
distance from the actual metric enters with a constant `C₀` that depends only on the bound of the
localized symbol itself.

* `fixedRowsFlux`: the Fourier transform of the flux `g ∇ w`, without the factor `i`.
* `FixedRowsMetric`: the relations between the symbols.
* `exists_fixedRows_divergence`: the comparison.
-/

public section

noncomputable section

open Function MeasureTheory

namespace NLW

local notation "J" => japaneseBracket
local notation "Λ" => (scalarBracketFrequency : Space → ℝ)
local notation "σ₁" => (fun t : ℝ ↦ Real.smoothTransition (t - 1))

/-- The derivative `2 π y_j u`. -/
@[expose] def fixedRowsGrad (u : Space → ℂ) (j : Fin 3) (y : Space) : ℂ :=
  ((2 * Real.pi * y j : ℝ) : ℂ) * u y

/-- The component `i` of the flux `(1 + h) ∇ w`, on the Fourier side. -/
@[expose] def fixedRowsFlux (p : Fin 3 → Fin 3 → Space → ℂ) (u : Space → ℂ) (i : Fin 3)
    (y : Space) : ℂ :=
  fixedRowsGrad u i y + ∑ j, weylFourierOp volume (fun z _ ↦ p i j z) (fixedRowsGrad u j) y

/-- The data of a localized symbol `q`, its products `m i j` with the entries of the smooth metric
perturbation `p'`, and the symbol `r` of the smooth quadratic form. -/
structure FixedRowsMetric (C C₁ H c₁ c₂ : ℝ) (q r : Space → Space → ℂ)
    (p' : Fin 3 → Fin 3 → Space → ℂ) (m : Fin 3 → Fin 3 → Space → Space → ℂ) : Prop where
  sym : FixedRowsSym C H c₁ c₂ q
  amp : FixedRowsAmp C r
  pot : ∀ i j, FixedRowsAmp C fun z _ ↦ p' i j z
  prodSym : ∀ i j, FixedRowsSym C H c₁ c₂ (m i j)
  product : ∀ i j (f : Space → ℂ), Measurable f → (∃ B, ∀ x, ‖f x‖ ≤ B) → ∀ x,
    weylPairIntegral volume volume (fun w ξ ↦ fixedRowsFreq H i q w.1 ξ * p' i j w.2) f x =
      weylFourierOp volume (fixedRowsFreq H i (m i j)) f x
  quadratic : ∀ z ξ, ‖(∑ i, (fixedRowsDir i (fixedRowsFreq H i q) z ξ +
    ∑ j, fixedRowsDir j (fixedRowsFreq H i (m i j)) z ξ)) - r z ξ‖ ≤ C₁ * H * (J z ^ (8 : ℕ))⁻¹

section Flux

variable {p p' : Fin 3 → Fin 3 → Space → ℂ} {u : Space → ℂ} {C e a B : ℝ}

theorem measurable_fixedRowsGrad (hu : Measurable u) (j : Fin 3) : Measurable (fixedRowsGrad u j) :=
  (Complex.measurable_ofReal.comp ((measurable_fixedRows_coordinate j).const_mul _)).mul hu

theorem norm_fixedRowsGrad_le (u : Space → ℂ) (j : Fin 3) (y : Space) :
    ‖fixedRowsGrad u j y‖ ≤ ‖(Λ y : ℂ) * u y‖ := by
  rw [fixedRowsGrad, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (fixedRows_bracket_pos y).le, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (fixedRows_coordinate_le y j) (norm_nonneg _)

theorem fixedRowsGrad_le (hu : Measurable u) (ha : FixedRowsLe (fun x ↦ (Λ x : ℂ) * u x) a)
    (j : Fin 3) : FixedRowsLe (fixedRowsGrad u j) a := by
  simpa only [one_mul] using ha.of_norm_le (measurable_fixedRowsGrad hu j).aestronglyMeasurable
    zero_le_one fun x ↦ (norm_fixedRowsGrad_le u j x).trans_eq (one_mul _).symm

theorem measurable_fixedRowsFlux (hp : ∀ i j, FixedRowsAmp C fun z _ ↦ p i j z) (hu : Measurable u)
    (i : Fin 3) : Measurable (fixedRowsFlux p u i) :=
  (measurable_fixedRowsGrad hu i).add (Finset.measurable_fun_sum _ fun j _ ↦
    measurable_fixedRows_op (hp i j).measurable (measurable_fixedRowsGrad hu j))

/-- The flux is bounded by the bracket norm. -/
theorem fixedRowsFlux_le (hp : ∀ i j, FixedRowsAmp C fun z _ ↦ p i j z) (hu : Measurable u)
    (ha : FixedRowsLe (fun x ↦ (Λ x : ℂ) * u x) a) (i : Fin 3) :
    FixedRowsLe (fixedRowsFlux p u i) ((1 + 3 * (fixedRowsMass * C)) * a) := by
  refine ((fixedRowsGrad_le hu ha i).add (FixedRowsLe.sum Finset.univ fun j _ ↦
    ((hp i j).op_le (measurable_fixedRowsGrad hu j) (fixedRowsGrad_le hu ha j)).2)).mono
      (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- The flux has a square integrable first moment. -/
theorem exists_fixedRowsFlux_bracket_le (hp : ∀ i j, FixedRowsAmp C fun z _ ↦ p i j z)
    (hu : Measurable u) (hB : ∀ x, J x ^ 4 * ‖(Λ x : ℂ) * u x‖ ≤ B) (i : Fin 3) :
    ∃ b, FixedRowsLe (fun y ↦ (J y : ℂ) * fixedRowsFlux p u i y) b := by
  have hg (j : Fin 3) (x : Space) : J x ^ 4 * ‖fixedRowsGrad u j x‖ ≤ B :=
    (mul_le_mul_of_nonneg_left (norm_fixedRowsGrad_le u j x)
      (pow_nonneg (japaneseBracket_pos x).le _)).trans (hB x)
  choose b hb using fun j ↦ exists_fixedRowsLe_bracket (measurable_fixedRowsGrad hu j) (hg j)
  refine ⟨_, ((hb i).add (FixedRowsLe.sum Finset.univ fun j _ ↦
    (hp i j).bracket_op_le (measurable_fixedRowsGrad hu j) (hb j))).congr (.of_forall fun y ↦ ?_)⟩
  simp only [fixedRowsFlux, mul_add, Finset.mul_sum]

end Flux

variable {η C C₁ c₁ c₂ : ℝ}

/-- The two metrics under a localized symbol, for one entry of the metric. -/
theorem fixedRows_entry_le {H C₀ e a B : ℝ} (hH : 0 ≤ H) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    {q r : Space → Space → ℂ} {p p' : Fin 3 → Fin 3 → Space → ℂ}
    {m : Fin 3 → Fin 3 → Space → Space → ℂ} (h : FixedRowsMetric C C₁ H c₁ c₂ q r p' m)
    (hq₀ : FixedRowsAmp C₀ q) (hp : ∀ i j, FixedRowsAmp e fun z _ ↦ p i j z - p' i j z)
    {u : Space → ℂ} (hu : Measurable u) (hB : ∀ x, ‖(Λ x : ℂ) * u x‖ ≤ B)
    (ha : FixedRowsLe (fun x ↦ (Λ x : ℂ) * u x) a) (i j : Fin 3) :
    FixedRowsLe (fun x ↦ weylFourierOp volume (fixedRowsFreq H i q)
        (weylFourierOp volume (fun z _ ↦ p i j z) (fixedRowsGrad u j)) x -
      weylFourierOp volume (fixedRowsDir j (fixedRowsFreq H i (m i j))) (fun y ↦ (Λ y : ℂ) * u y) x)
      ((fixedRowsMass * (2 * Real.pi * (c₂ + 1) * C) * (fixedRowsMass * C) +
        fixedRowsMass * (2 * Real.pi * (c₂ + 1) * C * (2 * Real.pi / c₁))) * H * a +
        fixedRowsMass * (2 * Real.pi * c₂) * fixedRowsMass * (C₀ * e) * a) := by
  have hf := h.sym.freq hH hc₂ i
  have hW := measurable_fixedRowsGrad hu j
  have hWB (x : Space) : ‖fixedRowsGrad u j x‖ ≤ B := (norm_fixedRowsGrad_le u j x).trans (hB x)
  have hWa := fixedRowsGrad_le hu ha j
  have hC := h.sym.nonneg
  have hπ := Real.two_pi_pos
  have hℓ : 0 ≤ 2 * Real.pi * (c₂ + 1) * C * H := by positivity
  -- the product rule for the smooth metric
  have h₁ := hf.toFixedRowsAmp.op_potential hℓ hf.lipschitz (h.pot i j) hW hWB hWa
  -- the difference of the metrics
  have h₂ := ((h.sym.freq_amp hq₀ hH hc₂ i).op_le (measurable_fixedRows_op (hp i j).measurable hW)
    ((hp i j).op_le hW hWa).2).2
  -- the direction of the frequency
  have h₃ := ((h.prodSym i j).freq hH hc₂ i).op_direction hH hc₁ j hu ha
  refine (((h₁.add h₂).add h₃).mono (le_of_eq (by ring))).congr ?_
  have e₁ : weylFourierOp volume (fun z _ ↦ p i j z) (fixedRowsGrad u j) = fun x ↦
      weylFourierOp volume (fun z _ ↦ p' i j z) (fixedRowsGrad u j) x +
        weylFourierOp volume (fun z _ ↦ p i j z - p' i j z) (fixedRowsGrad u j) x := by
    funext x
    rw [← fixedRows_op_amp_add (h.pot i j) (hp i j) hW hWB x]
    simp only [add_sub_cancel]
  filter_upwards [hf.toFixedRowsAmp.op_add (measurable_fixedRows_op (h.pot i j).measurable hW)
    (measurable_fixedRows_op (hp i j).measurable hW) ((h.pot i j).op_le hW hWa).2
    ((hp i j).op_le hW hWa).2] with x hx
  rw [e₁, hx, h.product i j _ hW ⟨B, hWB⟩ x]
  change _ + (weylFourierOp volume (fixedRowsFreq H i (m i j)) (fixedRowsGrad u j) x - _) = _
  ring

/-- Lemma 8.8: the metric term of the second row on a time slice. The distance `e` of the actual
metric from the smooth one enters with the bound `C₀` of the localized symbol. -/
theorem exists_fixedRows_divergence (hη : 0 < η) (hη₁ : η ≤ 1) (hc₁ : 4 * η ≤ c₁)
    (hc₂ : 0 ≤ c₂) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {H : ℝ}, 0 < H → ∀ {q r : Space → Space → ℂ}
      {p p' : Fin 3 → Fin 3 → Space → ℂ} {m : Fin 3 → Fin 3 → Space → Space → ℂ},
      FixedRowsMetric C C₁ H c₁ c₂ q r p' m → ∀ {C₀ e : ℝ}, FixedRowsAmp C₀ q → e ≤ 1 →
      (∀ i j, FixedRowsAmp e fun z _ ↦ p i j z - p' i j z) →
      ∀ {u : Space → ℂ}, Measurable u → ∀ {B a : ℝ}, (∀ x, J x ^ 4 * ‖(Λ x : ℂ) * u x‖ ≤ B) →
        FixedRowsLe (fun x ↦ (Λ x : ℂ) * u x) a →
        FixedRowsLe (fun x ↦ weylFourierOp volume q (fun y ↦ ((H * carrierP σ₁ (H / η) y : ℝ) : ℂ) *
            ∑ i, ((2 * Real.pi * y i : ℝ) : ℂ) * fixedRowsFlux p u i y) x -
          weylFourierOp volume r (fun y ↦ (Λ y : ℂ) * u y) x)
          (K * H * a + 9 * (fixedRowsMass * (2 * Real.pi * c₂) * fixedRowsMass) * (C₀ * e) * a) := by
  have hc : 0 < c₁ := by linarith
  have hπ := Real.pi_pos
  have hM := fixedRowsMass_nonneg
  let A₁ := fixedRowsMass * (C * (8 * Real.pi / c₁ + Real.pi)) * (1 + 3 * (fixedRowsMass * (C + 1)))
  let A₂ := fixedRowsMass * (2 * Real.pi * (c₂ + 1) * C * (2 * Real.pi / c₁))
  let A₃ := fixedRowsMass * (2 * Real.pi * (c₂ + 1) * C) * (fixedRowsMass * C) + A₂
  have hA₁ : 0 ≤ A₁ := by positivity
  have hA₂ : 0 ≤ A₂ := by positivity
  have hA₃ : 0 ≤ A₃ := by positivity
  refine ⟨3 * A₁ + 3 * A₂ + 9 * A₃ + fixedRowsMass * C₁, by positivity, ?_⟩
  intro H hH q r p p' m h C₀ e hq₀ he₁ hp u hu B a hB ha
  have hJ₁ (x : Space) := one_le_japaneseBracket x
  have hB₀ (x : Space) : ‖(Λ x : ℂ) * u x‖ ≤ B :=
    (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (hJ₁ x))).trans (hB x)
  have hum : Measurable fun x ↦ (Λ x : ℂ) * u x :=
    (Complex.measurable_ofReal.comp measurable_fixedRows_bracket).mul hu
  have hpC (i j : Fin 3) : FixedRowsAmp (C + 1) fun z _ ↦ p i j z := by
    have h₁ := ((h.pot i j).add (hp i j)).mono (add_le_add_right he₁ C)
    simpa only [add_sub_cancel] using h₁
  have hN (i : Fin 3) := fixedRowsFlux_le hpC hu ha i
  have hNm (i : Fin 3) := measurable_fixedRowsFlux hpC hu i
  choose b hb using fun i ↦ exists_fixedRowsFlux_bracket_le hpC hu hB i
  -- the terms of the divergence
  let L (i : Fin 3) (y : Space) : ℂ :=
    ((H * carrierP σ₁ (H / η) y * (2 * Real.pi * y i) : ℝ) : ℂ) * fixedRowsFlux p u i y
  have hLm (i : Fin 3) : Measurable (L i) := (Complex.measurable_ofReal.comp
    (((measurable_fixedRows_cutoff H η).const_mul H).mul
      ((measurable_fixedRows_coordinate i).const_mul _))).mul (hNm i)
  have hL (i : Fin 3) : FixedRowsLe (L i) (2 * Real.pi * H * b i) := by
    refine (hb i).of_norm_le (hLm i).aestronglyMeasurable (by positivity) fun x ↦ ?_
    have hP := fixedRows_cutoff_mem H η x
    have hf := fixedRows_freq_le hH.le x i
    have e₀ : H * carrierP σ₁ (H / η) x * (2 * Real.pi * x i) =
        carrierP σ₁ (H / η) x * (H * (2 * Real.pi * x i)) := by ring
    dsimp only [L]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (japaneseBracket_pos x).le, Real.norm_eq_abs, e₀, abs_mul,
      abs_of_nonneg hP.1]
    calc
      _ ≤ 2 * Real.pi * (H * J x) * ‖fixedRowsFlux p u i x‖ := mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_left (abs_nonneg _) hP.2).trans hf) (norm_nonneg _)
      _ = _ := by ring
  have hsum := h.sym.toFixedRowsAmp.op_sum Finset.univ hLm hL
  -- the three comparisons
  have h₁ (i : Fin 3) := h.sym.op_freq_cutoff hH.le hη hη₁ hc₁ hc₂ i (hNm i) (hLm i)
    (fun _ ↦ rfl) (hN i) (hL i)
  have h₂ (i : Fin 3) := (h.sym.freq hH.le hc₂ i).op_direction hH.le hc i hu ha
  have h₃ (i j : Fin 3) := fixedRows_entry_le hH.le hc hc₂ h hq₀ hp hu hB₀ ha i j
  -- the total amplitude
  have hdir (i : Fin 3) := (h.sym.freq hH.le hc₂ i).toFixedRowsAmp.dir i
  have hdir' (i j : Fin 3) := ((h.prodSym i j).freq hH.le hc₂ i).toFixedRowsAmp.dir j
  have hrow (i : Fin 3) := (hdir i).add (FixedRowsAmp.sum Finset.univ fun j _ ↦ hdir' i j)
  have htot := FixedRowsAmp.sum Finset.univ fun i _ ↦ hrow i
  have hdiff : FixedRowsAmp (C₁ * H) fun z ξ ↦ (∑ i, (fixedRowsDir i (fixedRowsFreq H i q) z ξ +
      ∑ j, fixedRowsDir j (fixedRowsFreq H i (m i j)) z ξ)) - r z ξ :=
    ⟨htot.measurable.sub h.amp.measurable, h.quadratic⟩
  have h₄ := (hdiff.op_le hum ha).2
  have h₅ := (FixedRowsLe.sum Finset.univ fun i _ ↦ ((h₁ i).add (h₂ i)).add
    (FixedRowsLe.sum Finset.univ fun j _ ↦ h₃ i j)).add h₄
  refine (h₅.mono (le_of_eq ?_)).congr ?_
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, A₁, A₃, A₂]
    push_cast
    ring
  have h₆ : ∀ᵐ x, ∀ i, weylFourierOp volume (fixedRowsFreq H i q) (fixedRowsFlux p u i) x =
      weylFourierOp volume (fixedRowsFreq H i q) (fixedRowsGrad u i) x +
        ∑ j, weylFourierOp volume (fixedRowsFreq H i q)
          (weylFourierOp volume (fun z _ ↦ p i j z) (fixedRowsGrad u j)) x := by
    refine ae_all_iff.mpr fun i ↦ ?_
    have hf := (h.sym.freq hH.le hc₂ i).toFixedRowsAmp
    have hm (j : Fin 3) := measurable_fixedRows_op (hpC i j).measurable (measurable_fixedRowsGrad hu j)
    have hl (j : Fin 3) := ((hpC i j).op_le (measurable_fixedRowsGrad hu j)
      (fixedRowsGrad_le hu ha j)).2
    filter_upwards [hf.op_add (measurable_fixedRowsGrad hu i)
      (Finset.measurable_fun_sum Finset.univ fun j _ ↦ hm j) (fixedRowsGrad_le hu ha i)
      (FixedRowsLe.sum Finset.univ fun j _ ↦ hl j), hf.op_sum Finset.univ hm hl] with x hx₁ hx₂
    exact hx₁.trans (congrArg (_ + ·) hx₂)
  filter_upwards [hsum, h₆] with x hx₁ hx₂
  have e₁ : (fun y ↦ ((H * carrierP σ₁ (H / η) y : ℝ) : ℂ) *
      ∑ i, ((2 * Real.pi * y i : ℝ) : ℂ) * fixedRowsFlux p u i y) = fun y ↦ ∑ i, L i y := by
    funext y
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [L]
    push_cast
    ring
  have e₂ : weylFourierOp volume (fun z ξ ↦ (∑ i, (fixedRowsDir i (fixedRowsFreq H i q) z ξ +
      ∑ j, fixedRowsDir j (fixedRowsFreq H i (m i j)) z ξ)) - r z ξ) (fun y ↦ (Λ y : ℂ) * u y) x =
      (∑ i, (weylFourierOp volume (fixedRowsDir i (fixedRowsFreq H i q)) (fun y ↦ (Λ y : ℂ) * u y) x +
        ∑ j, weylFourierOp volume (fixedRowsDir j (fixedRowsFreq H i (m i j)))
          (fun y ↦ (Λ y : ℂ) * u y) x)) - weylFourierOp volume r (fun y ↦ (Λ y : ℂ) * u y) x := by
    rw [fixedRows_op_amp_sub htot h.amp hum hB₀ x,
      fixedRows_op_amp_sum Finset.univ (fun i _ ↦ hrow i) hum hB₀ x]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fixedRows_op_amp_add (hdir i) (FixedRowsAmp.sum Finset.univ fun j _ ↦ hdir' i j) hum hB₀ x,
      fixedRows_op_amp_sum Finset.univ (fun j _ ↦ hdir' i j) hum hB₀ x]
  rw [e₁, hx₁, e₂]
  simp only [hx₂, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  change _ + (∑ i, weylFourierOp volume (fixedRowsFreq H i q) (fixedRowsGrad u i) x - _) + _ + _ = _
  ring

end NLW

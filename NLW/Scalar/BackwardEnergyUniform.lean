module

public import NLW.Scalar.BackwardBesselEnergyData

import all NLW.Scalar.BackwardBesselEnergyData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Time-uniform constants for the backward wave energy

The transport estimate requires spatial moments through order two for the drift
and order one for the metric. The form and its time derivative use only
zeroth moments. Bounds on these moments stay uniform as the terminal time varies.
-/

public section

open MeasureTheory FourierTransform LineDeriv Set
open scoped ENNReal FourierTransform LineDeriv SchwartzMap

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "S" => 𝓢(Space, ℂ)
local notation "Op" => L² →L[ℂ] L²
local notation "Form" => L² →L[ℝ] L² →L[ℝ] ℝ
local notation "κ" => (2 * Real.pi)
local notation "m[" s "]" => backwardBesselMoment s

private theorem kappa_nonneg : 0 ≤ κ := by positivity

private theorem moment_order_mono (a : S) {s r : ℤ} (h : s.natAbs ≤ r.natAbs) :
    m[s] a ≤ m[r] a := by
  refine integral_mono (integrable_backwardBesselMoment_schwartz s a)
    (integrable_backwardBesselMoment_schwartz r a) fun ξ ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (one_le_japaneseBracket ξ) h) (norm_nonneg _)

/-- The coefficient operator is bounded by the constant part and the absolute
Fourier moment at the chart order. -/
theorem norm_backwardBesselCoefficient_le_moment (s : ℤ) (c : ℂ) (a : S) :
    ‖backwardBesselCoefficient s c a‖ ≤ ‖c‖ + (2 : ℝ) ^ s.natAbs * m[s] a := by
  unfold backwardBesselCoefficient
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_backwardBesselProduct_le s _ _ _))
  rw [norm_smul]
  simpa only [mul_one] using (mul_le_mul_of_nonneg_left
    (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := L²)) (norm_nonneg c))

private theorem uniform_derivativeProfile_apply (i : Fin 3) (a : S) (x : Space) :
    backwardBesselDerivativeProfile i a x = ((2 * (Real.pi : ℂ) * Complex.I) * (x i : ℂ)) * a x := by
  have h : (fun x : Space ↦ inner ℝ x (EuclideanSpace.basisFun (Fin 3) ℝ i)).HasTemperateGrowth :=
    ((innerSL ℝ (E := Space)).flip (EuclideanSpace.basisFun (Fin 3) ℝ i)).hasTemperateGrowth
  change (𝓕 (∂_{EuclideanSpace.basisFun (Fin 3) ℝ i} (𝓕⁻ a : S)) : S) x = _
  rw [SchwartzMap.fourier_lineDerivOp_eq, fourier_fourierInv_eq, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply h, Complex.real_smul, smul_eq_mul,
    EuclideanSpace.inner_basisFun_real]
  ring

/-- One spatial derivative of a coefficient uses one additional absolute Fourier moment. -/
theorem backwardBesselMoment_derivativeProfile_le (s : ℤ) (i : Fin 3) (a : S) :
    m[s] (backwardBesselDerivativeProfile i a) ≤ κ * m[(s.natAbs : ℤ) + 1] a := by
  unfold backwardBesselMoment
  rw [← integral_const_mul]
  refine integral_mono (integrable_backwardBesselMoment_schwartz s _)
    ((integrable_backwardBesselMoment_schwartz ((s.natAbs : ℤ) + 1) a).const_mul κ) fun x ↦ ?_
  have hx : ‖x i‖ ≤ japaneseBracket x := (PiLp.norm_apply_le x i).trans (norm_le_japaneseBracket x)
  rw [uniform_derivativeProfile_apply, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I,
    mul_one, Complex.norm_two, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have heq : ((s.natAbs : ℤ) + 1).natAbs = s.natAbs + 1 := by omega
  rw [heq, pow_succ]
  calc
    _ ≤ japaneseBracket x ^ s.natAbs * ((κ * japaneseBracket x) * ‖a x‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx kappa_nonneg) (norm_nonneg _))
        (pow_nonneg (japaneseBracket_pos x).le _)
    _ = _ := by ring

private theorem coeff_zero_le {R : ℝ} {c : ℂ} {a : S} (hc : ‖c‖ ≤ R) (ha : m[0] a ≤ R) :
    ‖backwardBesselCoefficient 0 c a‖ ≤ 2 * R := by
  have h := norm_backwardBesselCoefficient_le_moment 0 c a
  simp only [Int.natAbs_zero, pow_zero, one_mul] at h
  linarith only [h, hc, ha]

private theorem coeff_diff_zero_le {R : ℝ} {a : S} (ha : m[1] a ≤ R) (i : Fin 3) :
    ‖backwardBesselCoefficient 0 0 (backwardBesselDerivativeProfile i a)‖ ≤ κ * R := by
  have h := norm_backwardBesselCoefficient_le_moment 0 0 (backwardBesselDerivativeProfile i a)
  simp only [Int.natAbs_zero, pow_zero, one_mul, norm_zero, zero_add] at h
  apply h.trans
  exact (backwardBesselMoment_derivativeProfile_le 0 i a).trans
    (mul_le_mul_of_nonneg_left ha kappa_nonneg)

private theorem coeff_diff_one_le {R : ℝ} {a : S} (ha : m[2] a ≤ R) (i : Fin 3) :
    ‖backwardBesselCoefficient 1 0 (backwardBesselDerivativeProfile i a)‖ ≤ 2 * (κ * R) := by
  have h := norm_backwardBesselCoefficient_le_moment 1 0 (backwardBesselDerivativeProfile i a)
  simp only [Int.natAbs_one, pow_one, norm_zero, zero_add] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact (backwardBesselMoment_derivativeProfile_le 1 i a).trans
    (mul_le_mul_of_nonneg_left ha kappa_nonneg)

private theorem comp_bound {P Q : Op} {p q : ℝ} (hP : ‖P‖ ≤ p) (hQ : ‖Q‖ ≤ q) :
    ‖P.comp Q‖ ≤ p * q :=
  (P.opNorm_comp_le Q).trans (mul_le_mul hP hQ (norm_nonneg _) ((norm_nonneg _).trans hP))

private theorem fin_three_sum_bound {f : Fin 3 → ℝ} {R : ℝ} (hf : ∀ i, f i ≤ R) :
    (∑ i, f i) ≤ 3 * R := by
  calc
    _ ≤ ∑ _ : Fin 3, R := Finset.sum_le_sum fun i _ ↦ hf i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat]

private theorem norm_diff_drift_le {R : ℝ} (hR : 0 ≤ R) (a : Fin 3 → S)
    (ha : ∀ j, m[2] (a j) ≤ R) (i : Fin 3) :
    ‖backwardBesselDrift 1 0 (fun j ↦ backwardBesselDerivativeProfile i (a j))‖ ≤
      6 * κ ^ 2 * R := by
  have h₀ (j : Fin 3) := coeff_diff_zero_le ((moment_order_mono (a j)
    (s := 1) (r := 2) (by decide)).trans (ha j)) i
  have h₁ (j : Fin 3) := coeff_diff_one_le (ha j) i
  unfold backwardBesselDrift
  simp only [sub_self, Pi.zero_apply, norm_smul, norm_div, norm_one, Complex.norm_two]
  have hterm (j : Fin 3) :
      ‖(backwardBesselCoefficient 0 0 (backwardBesselDerivativeProfile i (a j))).comp
          (backwardBesselDeriv j) +
        (backwardBesselDeriv j).comp
          (backwardBesselCoefficient 1 0 (backwardBesselDerivativeProfile i (a j)))‖ ≤
        4 * κ ^ 2 * R := by
    refine (norm_add_le _ _).trans ((add_le_add (comp_bound (h₀ j) (norm_backwardBesselDeriv_le j))
      (comp_bound (norm_backwardBesselDeriv_le j) (h₁ j))).trans ?_)
    nlinarith only [mul_nonneg (sq_nonneg κ) hR]
  calc
    _ ≤ (1 / 2 : ℝ) * (3 * (4 * κ ^ 2 * R)) :=
      mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (fin_three_sum_bound hterm)) (by norm_num)
    _ = _ := by ring

private theorem norm_transport_coeff_le {R : ℝ} (c : Fin 3 → ℂ) (a : Fin 3 → S) (b : S)
    (hc : ∀ i, ‖c i‖ ≤ R) (ha : ∀ i, m[0] (a i) ≤ R) (hb : m[1] b ≤ R) :
    ‖backwardBesselTransportCoefficient c a b‖ ≤ 6 * κ * R ^ 2 := by
  unfold backwardBesselTransportCoefficient
  calc
    _ ≤ 3 * ((2 * R) * (κ * R)) := (norm_sum_le _ _).trans
      (fin_three_sum_bound (fun i ↦ comp_bound (coeff_zero_le (hc i) (ha i)) (coeff_diff_zero_le hb i)))
    _ = _ := by ring

/-- The transport constant is controlled by order-two drift moments, order-one
metric moments, and the sizes of the constant coefficients. -/
theorem backwardBesselTransportFormBound_le_moments {R : ℝ} (hR : 0 ≤ R)
    (c : Fin 3 → ℂ) (a : Fin 3 → S) (d : Fin 3 → Fin 3 → ℝ) (b : Fin 3 → Fin 3 → S)
    (hc : ∀ i, ‖c i‖ ≤ R) (ha : ∀ i, m[2] (a i) ≤ R)
    (hd : ∀ i j, ‖d i j‖ ≤ R) (hb : ∀ i j, m[1] (b i j) ≤ R) :
    backwardBesselTransportFormBound c a d b ≤ 270 * κ ^ 3 * R ^ 2 := by
  have ha₀ (i : Fin 3) : m[0] (a i) ≤ R :=
    ((moment_order_mono (a i) (s := 0) (r := 2) (by decide)).trans (ha i))
  have hcoeff (i j : Fin 3) : ‖backwardBesselCoefficient 0 (d i j : ℂ) (b i j)‖ ≤ 2 * R :=
    coeff_zero_le (by simpa only [Complex.norm_real] using hd i j)
      ((moment_order_mono (b i j) (s := 0) (r := 1) (by decide)).trans (hb i j))
  unfold backwardBesselTransportFormBound
  calc
    _ ≤ 3 * (3 * (30 * κ ^ 3 * R ^ 2)) := by
      refine fin_three_sum_bound fun i ↦ fin_three_sum_bound fun j ↦ ?_
      have hE₁ := norm_diff_drift_le hR a ha i
      have hE₂ := norm_diff_drift_le hR a ha j
      have hD₁ := norm_backwardBesselDeriv_le i
      have hD₂ := norm_backwardBesselDeriv_le j
      have hC := hcoeff i j
      have hK := norm_transport_coeff_le c a (b i j) hc ha₀ (hb i j)
      have h₁ := comp_bound hC hD₂
      have h₂ := comp_bound hC hE₂
      have h₃ := comp_bound hK hD₂
      have hs := (norm_sub_le _ _).trans (add_le_add h₂ h₃)
      refine (add_le_add
        (mul_le_mul hE₁ h₁ (norm_nonneg _) (by positivity))
        (mul_le_mul hD₁ hs (norm_nonneg _) kappa_nonneg)).trans ?_
      ring_nf
      rfl
    _ = _ := by ring

private theorem norm_inner_form_entry_le {R : ℝ} (i j : Fin 3)
    {c : ℝ} {a : S} (hc : ‖c‖ ≤ R) (ha : m[0] a ≤ R) (u v : L²) :
    ‖(inner ℂ (backwardBesselDeriv i u)
      (backwardBesselCoefficient 0 (c : ℂ) a (backwardBesselDeriv j v))).re‖ ≤
      (2 * κ ^ 2 * R) * ‖u‖ * ‖v‖ := by
  have hC := coeff_zero_le (c := (c : ℂ)) (by simpa only [Complex.norm_real] using hc) ha
  have hD₁ := comp_bound hC (norm_backwardBesselDeriv_le j)
  have hD₂ := norm_backwardBesselDeriv_le i
  have hleft := ((backwardBesselDeriv i).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right hD₂ (norm_nonneg _))
  have hright := (((backwardBesselCoefficient 0 (c : ℂ) a).comp
    (backwardBesselDeriv j)).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hD₁ (norm_nonneg _))
  rw [Real.norm_eq_abs]
  calc
    _ ≤ ‖inner ℂ (backwardBesselDeriv i u)
        (backwardBesselCoefficient 0 (c : ℂ) a (backwardBesselDeriv j v))‖ := Complex.abs_re_le_norm _
    _ ≤ ‖backwardBesselDeriv i u‖ *
        ‖backwardBesselCoefficient 0 (c : ℂ) a (backwardBesselDeriv j v)‖ := norm_inner_le_norm _ _
    _ ≤ (κ * ‖u‖) * ((2 * R * κ) * ‖v‖) :=
      mul_le_mul hleft hright (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem norm_form_le_moments {R : ℝ} (hR : 0 ≤ R) (F : Form)
    (c : Fin 3 → Fin 3 → ℝ) (a : Fin 3 → Fin 3 → S)
    (hF : ∀ u v, F u v = backwardBesselForm c a u v)
    (hc : ∀ i j, ‖c i j‖ ≤ R) (ha : ∀ i j, m[0] (a i j) ≤ R) :
    ‖F‖ ≤ 18 * κ ^ 2 * R := by
  refine F.opNorm_le_bound (by positivity) fun u ↦
    (F u).opNorm_le_bound (by positivity) fun v ↦ ?_
  rw [hF, backwardBesselForm]
  simp only [← backwardBesselCoefficient_zero_eq_formCoeff]
  calc
    _ ≤ 3 * (3 * ((2 * κ ^ 2 * R) * ‖u‖ * ‖v‖)) :=
      (norm_sum_le _ _).trans (fin_three_sum_bound fun i ↦
        (norm_sum_le _ _).trans (fin_three_sum_bound fun j ↦
          norm_inner_form_entry_le i j (hc i j) (ha i j) u v))
    _ = _ := by ring

/-- Zeroth moments of the metric bound the energy form in operator norm. -/
theorem norm_backwardBesselEnergyForm_le_moments
    (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily) (t : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hc : ∀ i j, ‖(g i j).constant t‖ ≤ R) (ha : ∀ i j, m[0] ((g i j).profile t) ≤ R) :
    ‖backwardBesselEnergyForm g t‖ ≤ 18 * κ ^ 2 * R :=
  norm_form_le_moments hR (backwardBesselEnergyForm g t) _ _
    (backwardBesselEnergyForm_apply g t)
    (fun i j ↦ (Complex.abs_re_le_norm _).trans (hc i j)) ha

/-- Zeroth moments of the metric time derivatives, including the derivative of
the spatially constant part, bound the differentiated form in operator norm. -/
theorem norm_backwardBesselEnergyFormDeriv_le_moments
    (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily) (t : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hc : ∀ i j, ‖(g i j).constantDeriv t‖ ≤ R) (ha : ∀ i j, m[0] ((g i j).profileDeriv t) ≤ R) :
    ‖backwardBesselEnergyFormDeriv g t‖ ≤ 18 * κ ^ 2 * R :=
  norm_form_le_moments hR (backwardBesselEnergyFormDeriv g t) _ _
    (backwardBesselEnergyFormDeriv_apply g t)
    (fun i j ↦ (Complex.abs_re_le_norm _).trans (hc i j)) ha

/-- The one-sided transport coefficient in the wave energy estimate is bounded
by low spatial Fourier moments at each time. -/
theorem backwardBesselEnergyTransportBound_le_moments
    (v : Fin 3 → BackwardBesselCoefficientFamily) (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)
    (t : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hc : ∀ i, ‖(v i).constant t‖ ≤ R) (ha : ∀ i, m[2] ((v i).profile t) ≤ R)
    (hd : ∀ i j, ‖(g i j).constant t‖ ≤ R) (hb : ∀ i j, m[1] ((g i j).profile t) ≤ R) :
    backwardBesselEnergyTransportBound v g t ≤ 135 * κ ^ 3 * R ^ 2 := by
  unfold backwardBesselEnergyTransportBound
  have h := backwardBesselTransportFormBound_le_moments hR _ _ _ _ hc ha
    (fun i j ↦ (Complex.abs_re_le_norm _).trans (hd i j)) hb
  linarith only [h]

/-- A common moment bound on a full time tail gives the form, frozen time
derivative, and transported form bounds with constants independent of any
terminal time. -/
theorem backwardBesselEnergy_uniform_on_tail
    (v : Fin 3 → BackwardBesselCoefficientFamily) (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)
    {a R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ t ∈ Ioi a, ∀ i, ‖(v i).constant t‖ ≤ R ∧ m[2] ((v i).profile t) ≤ R)
    (hg : ∀ t ∈ Ioi a, ∀ i j, ‖(g i j).constant t‖ ≤ R ∧ m[1] ((g i j).profile t) ≤ R)
    (hgt : ∀ t ∈ Ioi a, ∀ i j, ‖(g i j).constantDeriv t‖ ≤ R ∧ m[0] ((g i j).profileDeriv t) ≤ R)
    {B : ℝ → Space → Fin 3 → Fin 3 → ℝ}
    (hreal : ∀ t ∈ Ioi a, ∀ i x,
      (backwardBesselPhysicalCoefficient ((v i).constant t) ((v i).profile t) x).im = 0)
    (hB : ∀ t ∈ Ioi a, ∀ x i j, (B t x i j : ℂ) =
      backwardBesselPhysicalCoefficient (((g i j).constant t).re : ℂ) ((g i j).profile t) x)
    (hsymm : ∀ t ∈ Ioi a, ∀ x i j, B t x i j = B t x j i) :
    ∀ t ∈ Ioi a,
      ‖backwardBesselEnergyForm g t‖ ≤ 18 * κ ^ 2 * R ∧
      (∀ u : L², |backwardBesselEnergyFormDeriv g t u u| ≤ (18 * κ ^ 2 * R) * ‖u‖ ^ 2) ∧
      ∀ u : L²,
        |backwardBesselEnergyForm g t (backwardBesselLower 1 u)
          (backwardBesselDrift 2 (fun i ↦ (v i).constant t) (fun i ↦ (v i).profile t) u)| ≤
          (135 * κ ^ 3 * R ^ 2) * ‖backwardBesselLower 1 u‖ ^ 2 := by
  intro t ht
  have hF := norm_backwardBesselEnergyForm_le_moments g t hR (fun i j ↦ (hg t ht i j).1)
    (fun i j ↦ ((moment_order_mono ((g i j).profile t) (s := 0) (r := 1) (by decide)).trans
      (hg t ht i j).2))
  have hFt := norm_backwardBesselEnergyFormDeriv_le_moments g t hR
    (fun i j ↦ (hgt t ht i j).1) (fun i j ↦ (hgt t ht i j).2)
  have hT := backwardBesselEnergyTransportBound_le_moments v g t hR
    (fun i ↦ (hv t ht i).1) (fun i ↦ (hv t ht i).2)
    (fun i j ↦ (hg t ht i j).1) (fun i j ↦ (hg t ht i j).2)
  exact ⟨hF, fun u ↦ (abs_backwardBesselEnergyFormDeriv_apply_le g t u).trans
    (mul_le_mul_of_nonneg_right hFt (sq_nonneg _)),
    fun u ↦ (abs_backwardBesselEnergyForm_transport_le v g t
      (hreal t ht) (hB t ht) (hsymm t ht) u).trans (mul_le_mul_of_nonneg_right hT (sq_nonneg _))⟩

end NLW

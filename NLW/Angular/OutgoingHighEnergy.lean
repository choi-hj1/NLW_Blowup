module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Outgoing energy with at least one scaled radial derivative

The differentiated energy controls the time integral of the squared velocity norm.
Its Gronwall coefficient is constant in time, including at the initial scale ε² R₀.
-/

public section

open MeasureTheory Set

namespace NLW

/-- Absorption for radial order m ≥ 1. The weighted Aₛ quadratic form is B,
the modified energy is E, and w, p, f, h are the field and forcing norms.
The lower bound on B uses Aₛ ≥ 1/2 and the matrix lower bound 1/2. -/
theorem outgoing_high_energy_deriv_le {m : ℕ} {ε C E e B w p f h d : ℝ}
    (hm : 1 ≤ m) (hC : 0 ≤ C) (hε : C * ε ≤ 1 / 16)
    (hB : w ^ 2 / 4 ≤ B) (hp : p ^ 2 ≤ e) (hE : e / 4 ≤ E)
    (hd : d ≤ (1 - 2 * (m : ℝ)) * B +
      C * (e + w * p + ε * w ^ 2 + w * f + p * h)) :
    d + w ^ 2 / 16 ≤ (6 * C + 16 * C ^ 2) * E +
      (4 * C ^ 2 + C / 2) * (f ^ 2 + h ^ 2) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hB₀ : 0 ≤ B := (div_nonneg (sq_nonneg w) (by norm_num)).trans hB
  have hneg : (1 - 2 * (m : ℝ)) * B ≤ -(w ^ 2 / 4) := by
    calc
      _ ≤ (-1 : ℝ) * B := mul_le_mul_of_nonneg_right (by linarith only [hm']) hB₀
      _ ≤ _ := by linarith only [hB]
  have hwp : C * (w * p) ≤ w ^ 2 / 16 + 4 * C ^ 2 * p ^ 2 := by
    nlinarith only [sq_nonneg (w / 4 - 2 * C * p)]
  have hwf : C * (w * f) ≤ w ^ 2 / 16 + 4 * C ^ 2 * f ^ 2 := by
    nlinarith only [sq_nonneg (w / 4 - 2 * C * f)]
  have hph : C * (p * h) ≤ C / 2 * (p ^ 2 + h ^ 2) := by
    exact (mul_le_mul_of_nonneg_left (show p * h ≤ (p ^ 2 + h ^ 2) / 2 by
      nlinarith only [sq_nonneg (p - h)]) hC).trans_eq (by ring)
  have hsmall := mul_le_mul_of_nonneg_right hε (sq_nonneg w)
  have he₄ : e ≤ 4 * E := by linarith only [hE]
  have he := mul_le_mul_of_nonneg_left he₄ hC
  have hP := mul_le_mul_of_nonneg_left (hp.trans he₄)
    (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg C)) (div_nonneg hC (by norm_num)) :
      0 ≤ 4 * C ^ 2 + C / 2)
  have hf₀ := mul_nonneg (div_nonneg hC (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg f)
  have hh₀ := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg C)) (sq_nonneg h)
  linarith only [hd, hneg, hwp, hwf, hph, hsmall, he, hP, hf₀, hh₀]

/-- Gronwall with dissipation and an integrable nonnegative source. The derivative
inequality holds on the interior and the energy is continuous at the endpoints. -/
theorem energy_add_integral_dissipation_le {a b K : ℝ} {E E' D G : ℝ → ℝ}
    (hab : a ≤ b) (hK : 0 ≤ K) (hE : ContinuousOn E (Icc a b))
    (hD : IntervalIntegrable D volume a b) (hG : IntervalIntegrable G volume a b)
    (hD₀ : ∀ t ∈ Icc a b, 0 ≤ D t) (hG₀ : ∀ t ∈ Icc a b, 0 ≤ G t)
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt E (E' t) t)
    (hle : ∀ t ∈ Ioo a b, E' t + D t ≤ K * E t + G t) :
    E b + (∫ t in a..b, D t) ≤ Real.exp (K * (b - a)) *
      (E a + ∫ t in a..b, G t) := by
  let weight (t : ℝ) := Real.exp (-(K * (t - a)))
  have hw : Continuous weight :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)).neg
  have hw' (t : ℝ) : HasDerivAt weight (-(K * weight t)) t := by
    simpa only [weight, Pi.neg_apply, id_eq, mul_one, neg_mul, mul_comm] using
      ((((hasDerivAt_id t).sub_const a).const_mul K).neg.exp)
  have hw₀ (t : ℝ) : 0 < weight t := Real.exp_pos _
  have hwG := hG.continuousOn_mul hw.continuousOn
  have hwD := hD.continuousOn_mul hw.continuousOn
  have hstep := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    (g := fun t ↦ weight t * E t) (g' := fun t ↦ -(K * weight t) * E t + weight t * E' t)
    hab (hw.continuousOn.mul hE)
    (fun t ht ↦ ((hw' t).mul (hderiv t ht)).hasDerivWithinAt)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp (hwG.sub hwD))
    (fun t ht ↦ by
      have h := mul_le_mul_of_nonneg_left (hle t ht) (hw₀ t).le
      linarith only [h])
  have hGle : (∫ t in a..b, weight t * G t) ≤ ∫ t in a..b, G t := by
    apply intervalIntegral.integral_mono_on hab hwG hG
    intro t ht
    have hwle : weight t ≤ 1 := Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hK (sub_nonneg.mpr ht.1)))
    exact mul_le_of_le_one_left (hG₀ t ht) hwle
  have hDle : weight b * (∫ t in a..b, D t) ≤ ∫ t in a..b, weight t * D t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hab (hD.const_mul _) hwD
    intro t ht
    apply mul_le_mul_of_nonneg_right _ (hD₀ t ht)
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (sub_le_sub_right ht.2 a) hK))
  rw [intervalIntegral.integral_sub hwG hwD] at hstep
  have hwa : weight a = 1 := by
    simp only [weight, sub_self, mul_zero, neg_zero, Real.exp_zero]
  rw [hwa, one_mul] at hstep
  have hscaled : weight b * (E b + ∫ t in a..b, D t) ≤ E a + ∫ t in a..b, G t := by
    linarith only [hstep, hGle, hDle]
  have hcancel : Real.exp (K * (b - a)) * weight b = 1 := by
    change Real.exp (K * (b - a)) * Real.exp (-(K * (b - a))) = 1
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  simpa only [← mul_assoc, hcancel, one_mul] using
    mul_le_mul_of_nonneg_left hscaled (Real.exp_nonneg (K * (b - a)))

/-- The higher-radial Gronwall coefficient has integral K(s-s₀), bounded
uniformly on bounded outgoing intervals with s₀ = ε² R₀. -/
theorem outgoing_high_energy_coefficient_integral {ε R₀ s₀ s S C : ℝ}
    (hε : 0 < ε) (hR₀ : 0 < R₀) (hs₀ : s₀ = ε ^ 2 * R₀)
    (hs : s₀ ≤ s) (hS : s ≤ S) (hC : 0 ≤ C) :
    IntervalIntegrable (fun _ ↦ 6 * C + 16 * C ^ 2) volume s₀ s ∧
    (∫ _ in s₀..s, (6 * C + 16 * C ^ 2)) =
      (6 * C + 16 * C ^ 2) * (s - ε ^ 2 * R₀) ∧
    0 ≤ (∫ _ in s₀..s, (6 * C + 16 * C ^ 2)) ∧
    (∫ _ in s₀..s, (6 * C + 16 * C ^ 2)) ≤ (6 * C + 16 * C ^ 2) * S := by
  have hK : 0 ≤ 6 * C + 16 * C ^ 2 :=
    add_nonneg (mul_nonneg (by norm_num) hC) (mul_nonneg (by norm_num) (sq_nonneg C))
  have ha : 0 ≤ s₀ := hs₀ ▸ (mul_pos (sq_pos_of_pos hε) hR₀).le
  refine ⟨continuous_const.intervalIntegrable _ _, ?_⟩
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (s - s₀)]
  exact ⟨by rw [hs₀], mul_nonneg hK (sub_nonneg.mpr hs),
    mul_le_mul_of_nonneg_left ((sub_le_self s ha).trans hS) hK⟩


/-- The local higher-radial estimate from the outgoing differentiated energy inequality.
The time supremum is taken over the entire interval, and the forcing enters only
through the time integral of its squared norms. The same `(ε ^ 3)⁻¹` scales
the initial energy norm, the final energy and dissipation norms, and the forcing. -/
theorem outgoing_high_energy_estimate {m : ℕ} {ε R₀ s₀ s C : ℝ}
    {E E' B w p f h : ℝ → ℝ}
    (hm : 1 ≤ m) (hε : 0 < ε) (hR₀ : 0 < R₀) (hs₀ : s₀ = ε ^ 2 * R₀)
    (hs : s₀ ≤ s) (hC : 0 ≤ C) (hsmall : C * ε ≤ 1 / 16)
    (hcont : ContinuousOn E (Icc s₀ s))
    (hw : IntervalIntegrable (fun t ↦ w t ^ 2) volume s₀ s)
    (hforce : IntervalIntegrable (fun t ↦ f t ^ 2 + h t ^ 2) volume s₀ s)
    (hderiv : ∀ t ∈ Ioo s₀ s, HasDerivAt E (E' t) t)
    (hB : ∀ t ∈ Ioo s₀ s, w t ^ 2 / 4 ≤ B t)
    (hlo : ∀ t ∈ Icc s₀ s, (t * w t ^ 2 + p t ^ 2) / 4 ≤ E t)
    (hhi : E s₀ ≤ 4 * (s₀ * w s₀ ^ 2 + p s₀ ^ 2))
    (hout : ∀ t ∈ Ioo s₀ s, E' t ≤ (1 - 2 * (m : ℝ)) * B t +
      C * (t * w t ^ 2 + p t ^ 2 + w t * p t + ε * w t ^ 2 +
        w t * f t + p t * h t)) :
    (ε ^ 3)⁻¹ * ((⨆ t : Icc s₀ s, Real.sqrt (t.val * w t ^ 2 + p t ^ 2)) +
      Real.sqrt (∫ t in s₀..s, w t ^ 2)) ≤
      6 * Real.sqrt (Real.exp ((6 * C + 16 * C ^ 2) * (s - ε ^ 2 * R₀))) *
      (2 * ((ε ^ 3)⁻¹ * Real.sqrt (s₀ * w s₀ ^ 2 + p s₀ ^ 2)) +
        Real.sqrt (4 * C ^ 2 + C / 2) *
          ((ε ^ 3)⁻¹ * Real.sqrt (∫ t in s₀..s, f t ^ 2 + h t ^ 2))) := by
  let K := 6 * C + 16 * C ^ 2
  let J := 4 * C ^ 2 + C / 2
  let e (t : ℝ) := t * w t ^ 2 + p t ^ 2
  let I := ∫ t in s₀..s, f t ^ 2 + h t ^ 2
  let M := Real.exp (K * (s - s₀)) * (4 * e s₀ + J * I)
  have ha : 0 ≤ s₀ := hs₀ ▸ (mul_pos (sq_pos_of_pos hε) hR₀).le
  have he (t : ℝ) (ht : s₀ ≤ t) : 0 ≤ e t :=
    add_nonneg (mul_nonneg (ha.trans ht) (sq_nonneg _)) (sq_nonneg _)
  have hK : 0 ≤ K := add_nonneg (mul_nonneg (by norm_num) hC)
    (mul_nonneg (by norm_num) (sq_nonneg C))
  have hJ : 0 ≤ J := add_nonneg (mul_nonneg (by norm_num) (sq_nonneg C))
    (div_nonneg hC (by norm_num))
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg_of_forall hs
    (fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hbound (t : ℝ) (ht : t ∈ Icc s₀ s) :
      E t + (∫ u in s₀..t, w u ^ 2) / 16 ≤ M := by
    have hsub : uIcc s₀ t ⊆ uIcc s₀ s := by
      rw [uIcc_of_le ht.1, uIcc_of_le hs]
      exact Icc_subset_Icc le_rfl ht.2
    have hG := energy_add_integral_dissipation_le (D := fun u ↦ w u ^ 2 / 16)
      (G := fun u ↦ J * (f u ^ 2 + h u ^ 2)) ht.1 hK
      (hcont.mono (Icc_subset_Icc le_rfl ht.2))
      ((hw.mono_set hsub).div_const 16) ((hforce.mono_set hsub).const_mul J)
      (fun u _ ↦ div_nonneg (sq_nonneg (w u)) (by norm_num))
      (fun _ _ ↦ mul_nonneg hJ (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (fun u hu ↦ hderiv u ⟨hu.1, hu.2.trans_le ht.2⟩)
      (fun u hu ↦ by
        have hu' : u ∈ Ioo s₀ s := ⟨hu.1, hu.2.trans_le ht.2⟩
        exact outgoing_high_energy_deriv_le hm hC hsmall (hB u hu')
          (le_add_of_nonneg_left (mul_nonneg (ha.trans hu.1.le) (sq_nonneg (w u))))
          (hlo u ⟨hu'.1.le, hu'.2.le⟩) (hout u hu'))
    rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul] at hG
    refine hG.trans ?_
    have hIt : (∫ u in s₀..t, f u ^ 2 + h u ^ 2) ≤ I :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Filter.Eventually.of_forall fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) hforce
    calc
      _ ≤ Real.exp (K * (t - s₀)) * (4 * e s₀ + J * I) :=
        mul_le_mul_of_nonneg_left (add_le_add hhi (mul_le_mul_of_nonneg_left hIt hJ))
          (Real.exp_nonneg _)
      _ ≤ M := mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 s₀) hK))
        (add_nonneg (mul_nonneg (by norm_num) (he s₀ le_rfl)) (mul_nonneg hJ hI))
  have hroot4 : Real.sqrt 4 = 2 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
    (by norm_num)
  have hsup : (⨆ t : Icc s₀ s, Real.sqrt (e t)) ≤ 2 * Real.sqrt M := by
    let : Nonempty (Icc s₀ s) := ⟨⟨s₀, le_rfl, hs⟩⟩
    apply ciSup_le
    intro t
    have hw₀ := intervalIntegral.integral_nonneg_of_forall (μ := volume) t.property.1
      (fun u ↦ sq_nonneg (w u))
    have hpoint := hbound t t.property
    have hlow := hlo t t.property
    calc
      Real.sqrt (e t) ≤ Real.sqrt (4 * M) := Real.sqrt_le_sqrt (by
        change e t.val / 4 ≤ E t at hlow
        linarith only [hpoint, hlow, hw₀])
      _ = 2 * Real.sqrt M := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hroot4]
  have hdiss : Real.sqrt (∫ t in s₀..s, w t ^ 2) ≤ 4 * Real.sqrt M := by
    have hEnd := hbound s ⟨hs, le_rfl⟩
    have hE₀ : 0 ≤ E s := (div_nonneg (he s hs) (by norm_num)).trans (hlo s ⟨hs, le_rfl⟩)
    calc
      _ ≤ Real.sqrt (16 * M) := Real.sqrt_le_sqrt (by linarith only [hEnd, hE₀])
      _ = _ := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16),
          show Real.sqrt 16 = 4 from (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)]
  have hsplit : Real.sqrt M ≤ Real.sqrt (Real.exp (K * (s - s₀))) *
      (2 * Real.sqrt (e s₀) + Real.sqrt J * Real.sqrt I) := by
    have hx : 0 ≤ 4 * e s₀ := mul_nonneg (by norm_num) (he s₀ le_rfl)
    have hy : 0 ≤ J * I := mul_nonneg hJ hI
    have hadd : Real.sqrt (4 * e s₀ + J * I) ≤ Real.sqrt (4 * e s₀) + Real.sqrt (J * I) := by
      apply (Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2
      have hcross := mul_nonneg (Real.sqrt_nonneg (4 * e s₀)) (Real.sqrt_nonneg (J * I))
      nlinarith only [Real.sq_sqrt hx, Real.sq_sqrt hy, hcross]
    change Real.sqrt (Real.exp (K * (s - s₀)) * (4 * e s₀ + J * I)) ≤ _
    rw [Real.sqrt_mul (Real.exp_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_mul hJ] at hadd
    rw [hroot4] at hadd
    exact hadd
  have hscale : 0 ≤ (ε ^ 3)⁻¹ := inv_nonneg.mpr (pow_nonneg hε.le _)
  have hsum : (⨆ t : Icc s₀ s, Real.sqrt (e t)) +
      Real.sqrt (∫ t in s₀..s, w t ^ 2) ≤ 6 * Real.sqrt M := by
    linarith only [hsup, hdiss]
  change (ε ^ 3)⁻¹ * ((⨆ t : Icc s₀ s, Real.sqrt (e t)) + _) ≤
    6 * Real.sqrt (Real.exp (K * (s - ε ^ 2 * R₀))) *
      (2 * ((ε ^ 3)⁻¹ * Real.sqrt (e s₀)) + Real.sqrt J * ((ε ^ 3)⁻¹ * Real.sqrt I))
  rw [← hs₀]
  calc
    _ ≤ (ε ^ 3)⁻¹ * (6 * Real.sqrt M) := mul_le_mul_of_nonneg_left hsum hscale
    _ ≤ (ε ^ 3)⁻¹ * (6 * (Real.sqrt (Real.exp (K * (s - s₀))) *
        (2 * Real.sqrt (e s₀) + Real.sqrt J * Real.sqrt I))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsplit (by norm_num)) hscale
    _ = _ := by ring


/-- The bootstrap bounds for the time coefficient and the symmetrizer imply the
three integrated comparisons used in the higher-radial estimate. The measure can
include the local exponential weight and can be restricted to a shrinking chart. -/
theorem outgoing_high_energy_integral_comparisons {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {t : ℝ} {A As u v QW QP : X → ℝ} (ht : 0 ≤ t)
    (hu : Integrable u μ) (hv : Integrable v μ)
    (henergy : Integrable (fun x ↦ A x * QW x + QP x) μ)
    (hdamp : Integrable (fun x ↦ As x * QW x) μ)
    (hpoint : ∀ᵐ x ∂μ, 0 ≤ u x ∧ 0 ≤ v x ∧ t / 2 ≤ A x ∧ A x ≤ 2 * t ∧
      1 / 2 ≤ As x ∧ u x / 2 ≤ QW x ∧ QW x ≤ 2 * u x ∧
      v x / 2 ≤ QP x ∧ QP x ≤ 2 * v x) :
    (∫ x, u x ∂μ) / 4 ≤ (∫ x, As x * QW x ∂μ) ∧
    (t * (∫ x, u x ∂μ) + (∫ x, v x ∂μ)) / 4 ≤ (∫ x, A x * QW x + QP x ∂μ) ∧
    (∫ x, A x * QW x + QP x ∂μ) ≤ 4 * (t * (∫ x, u x ∂μ) + (∫ x, v x ∂μ)) := by
  have hbase := (hu.const_mul t).add hv
  refine ⟨?_, ?_, ?_⟩
  · rw [← integral_div]
    apply integral_mono_ae (hu.div_const _) hdamp
    filter_upwards [hpoint] with x ⟨hx, _, _, _, has, hw, _, _, _⟩
    calc
      _ = (1 / 2) * (u x / 2) := by ring
      _ ≤ As x * QW x := mul_le_mul has hw (div_nonneg hx (by norm_num)) (by linarith only [has])
  · rw [← integral_const_mul, ← integral_add (hu.const_mul t) hv, ← integral_div]
    apply integral_mono_ae (hbase.div_const _) henergy
    filter_upwards [hpoint] with x ⟨hx, hvx, ha, _, _, hw, _, hp, _⟩
    have ha₀ : 0 ≤ A x := (div_nonneg ht (by norm_num)).trans ha
    have hAW := mul_le_mul ha hw (div_nonneg hx (by norm_num)) ha₀
    change (t * u x + v x) / 4 ≤ A x * QW x + QP x
    linarith only [hAW, hp, hvx]
  · rw [← integral_const_mul t, ← integral_add (hu.const_mul t) hv, ← integral_const_mul]
    apply integral_mono_ae henergy (hbase.const_mul _)
    filter_upwards [hpoint] with x ⟨hx, hvx, _, ha, _, hw, hW, _, hP⟩
    have hw₀ : 0 ≤ QW x := (div_nonneg hx (by norm_num)).trans hw
    have hAW := mul_le_mul ha hW hw₀ (mul_nonneg (by norm_num) ht)
    change A x * QW x + QP x ≤ 4 * (t * u x + v x)
    linarith only [hAW, hP, hvx]

/-- The higher-radial line of the outgoing estimate, with the supremum over
chart centers. The initial and forcing families have finite uniform bounds. -/
theorem outgoing_high_energy_sup_estimate {ι : Type*} [Nonempty ι]
    {m : ℕ} {ε R₀ s₀ s C : ℝ} {E E' B w p f h : ι → ℝ → ℝ}
    (hm : 1 ≤ m) (hε : 0 < ε) (hR₀ : 0 < R₀) (hs₀ : s₀ = ε ^ 2 * R₀)
    (hs : s₀ ≤ s) (hC : 0 ≤ C) (hsmall : C * ε ≤ 1 / 16)
    (hcont : ∀ y, ContinuousOn (E y) (Icc s₀ s))
    (hw : ∀ y, IntervalIntegrable (fun t ↦ w y t ^ 2) volume s₀ s)
    (hforce : ∀ y, IntervalIntegrable (fun t ↦ f y t ^ 2 + h y t ^ 2) volume s₀ s)
    (hderiv : ∀ y t, t ∈ Ioo s₀ s → HasDerivAt (E y) (E' y t) t)
    (hB : ∀ y t, t ∈ Ioo s₀ s → w y t ^ 2 / 4 ≤ B y t)
    (hlo : ∀ y t, t ∈ Icc s₀ s → (t * w y t ^ 2 + p y t ^ 2) / 4 ≤ E y t)
    (hhi : ∀ y, E y s₀ ≤ 4 * (s₀ * w y s₀ ^ 2 + p y s₀ ^ 2))
    (hout : ∀ y t, t ∈ Ioo s₀ s → E' y t ≤ (1 - 2 * (m : ℝ)) * B y t +
      C * (t * w y t ^ 2 + p y t ^ 2 + w y t * p y t + ε * w y t ^ 2 +
        w y t * f y t + p y t * h y t))
    (hinit : BddAbove (range fun y ↦ Real.sqrt (s₀ * w y s₀ ^ 2 + p y s₀ ^ 2)))
    (hsource : BddAbove (range fun y ↦ Real.sqrt (∫ t in s₀..s, f y t ^ 2 + h y t ^ 2))) :
    (ε ^ 3)⁻¹ * (⨆ y, (⨆ t : Icc s₀ s, Real.sqrt (t.val * w y t ^ 2 + p y t ^ 2)) +
      Real.sqrt (∫ t in s₀..s, w y t ^ 2)) ≤
      6 * Real.sqrt (Real.exp ((6 * C + 16 * C ^ 2) * (s - ε ^ 2 * R₀))) *
      (2 * ((ε ^ 3)⁻¹ * (⨆ y, Real.sqrt (s₀ * w y s₀ ^ 2 + p y s₀ ^ 2))) +
        Real.sqrt (4 * C ^ 2 + C / 2) *
          ((ε ^ 3)⁻¹ * (⨆ y, Real.sqrt (∫ t in s₀..s, f y t ^ 2 + h y t ^ 2)))) := by
  have hscale : 0 < (ε ^ 3)⁻¹ := inv_pos.mpr (pow_pos hε _)
  rw [mul_comm (a := (ε ^ 3)⁻¹)]
  apply (le_div_iff₀ hscale).mp
  apply ciSup_le
  intro y
  apply (le_div_iff₀ hscale).mpr
  rw [mul_comm _ ((ε ^ 3)⁻¹)]
  refine (outgoing_high_energy_estimate hm hε hR₀ hs₀ hs hC hsmall (hcont y)
    (hw y) (hforce y) (hderiv y) (hB y) (hlo y) (hhi y) (hout y)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  exact add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_ciSup hinit y) hscale.le)
      (by norm_num))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_ciSup hsource y) hscale.le)
      (Real.sqrt_nonneg _))

/-- The logarithmic bootstrap loss in the time derivative is uniformly controlled
from s₀ = ε² R₀ onwards. The factorial constant depends only on the logarithmic
power, so a prefactor R₀ raised to the power 1/8 still gives decay in R₀. -/
theorem outgoing_high_bootstrap_log_bound {ε R₀ s₀ t : ℝ} (D : ℕ)
    (hε : 0 < ε) (hR₀ : 0 < R₀) (hs₀ : s₀ = ε ^ 2 * R₀) (ht : s₀ ≤ t) :
    ε * (1 + Real.log (t / s₀)) ^ D / Real.sqrt t ≤
      Real.exp (1 / 2) * 2 ^ D * (D.factorial : ℝ) / Real.sqrt R₀ := by
  have ha : 0 < s₀ := hs₀ ▸ mul_pos (sq_pos_of_pos hε) hR₀
  have htp := ha.trans_le ht
  have hv : 0 ≤ Real.log (t / s₀) := Real.log_nonneg ((le_div_iff₀ ha).mpr (by simpa))
  let x := (1 + Real.log (t / s₀)) / 2
  have hx : 0 ≤ x := div_nonneg (add_nonneg zero_le_one hv) (by norm_num)
  have hfac : (0 : ℝ) < (D.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos D
  have hpow := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp x hx D)
  have hexp : Real.exp (Real.log (t / s₀) / 2) = Real.sqrt (t / s₀) := by
    symm
    apply (Real.sqrt_eq_iff_eq_sq (div_nonneg htp.le ha.le) (Real.exp_nonneg _)).2
    rw [pow_two, ← Real.exp_add, show Real.log (t / s₀) / 2 + Real.log (t / s₀) / 2 =
      Real.log (t / s₀) by ring, Real.exp_log (div_pos htp ha)]
  have hsplit : Real.exp x = Real.exp (1 / 2) * Real.sqrt (t / s₀) := by
    change Real.exp ((1 + Real.log (t / s₀)) / 2) = _
    rw [add_div, Real.exp_add, hexp]
  have hroot : Real.sqrt (t / s₀) = Real.sqrt t / (ε * Real.sqrt R₀) := by
    rw [Real.sqrt_div htp.le, hs₀, Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le]
  have hlog : 1 + Real.log (t / s₀) = 2 * x := by dsimp [x]; ring
  have hpoly := mul_le_mul_of_nonneg_left hpow (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) D)
  rw [← mul_pow, ← hlog, hsplit, hroot] at hpoly
  calc
    _ ≤ ε * (2 ^ D * (Real.exp (1 / 2) *
          (Real.sqrt t / (ε * Real.sqrt R₀)) * (D.factorial : ℝ))) / Real.sqrt t :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hε.le) (Real.sqrt_nonneg _)
    _ = _ := by
      field_simp [hε.ne', (Real.sqrt_pos.2 htp).ne', (Real.sqrt_pos.2 hR₀).ne']

end NLW

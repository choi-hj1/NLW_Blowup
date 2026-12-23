module

public import NLW.Angular.ModeInterchange
public import NLW.Angular.SourceProjection
public import NLW.Angular.ZonalDifference
public import NLW.Cauchy.Sphere
import NLW.Angular.ForwardSymbol
import NLW.Angular.BackwardSymbol
import NLW.Angular.MeanTimeDecay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform time decay for the spherical heat source integrals -/

public section

open MeasureTheory Set

namespace NLW

private theorem one_le_heat_time_weight {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    1 ≤ 1 + t / c :=
  le_add_of_nonneg_right (div_nonneg ht hc.le)

private theorem heat_time_weight_le {b c t : ℝ} (hc : 0 < c) (hcb : c ≤ b) (ht : 0 ≤ t) :
    1 + t / b ≤ 1 + t / c :=
  add_le_add le_rfl (div_le_div_of_nonneg_left ht hc hcb)

private theorem abs_setIntegral_le_of_inverse_square
    {a c A : ℝ} {s : Set ℝ} {g : ℝ → ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hA : 0 ≤ A)
    (hs : MeasurableSet s) (hsa : s ⊆ Ioi a) (hg : IntegrableOn g s)
    (h : ∀ t ∈ s, |g t| ≤ A * ((1 + t / c) ^ 2)⁻¹) :
    |∫ t in s, g t| ≤ A * c := by
  let W (t : ℝ) := ((1 + max t 0 / c) ^ 2)⁻¹
  have hW_nonneg (t : ℝ) : 0 ≤ W t := by
    dsimp [W]
    positivity
  have hW_eq {t : ℝ} (ht : 0 ≤ t) : W t = ((1 + t / c) ^ 2)⁻¹ := by
    simp only [W, max_eq_left ht]
  have hW_cont : Continuous W := by
    unfold W
    apply Continuous.inv₀ (by fun_prop)
    intro t
    positivity
  obtain ⟨hWi, hWint⟩ := integrableOn_Ioi_and_abs_integral_le_of_scaled_time_decay
    hc ha hW_cont 0 (M := 1) (fun t ht => by
      rw [abs_of_nonneg (hW_nonneg t), hW_eq (ha.trans ht.le), one_mul])
  have hWle : (∫ t in Ioi a, W t) ≤ c := by
    have hinv : (1 + a / c)⁻¹ ≤ 1 := by
      simpa only [inv_one] using inv_anti₀ zero_lt_one (one_le_heat_time_weight hc ha)
    norm_num at hWint
    exact (le_abs_self _).trans (hWint.trans (mul_le_of_le_one_right hc.le hinv))
  calc
    |∫ t in s, g t| ≤ ∫ t in s, |g t| := abs_integral_le_integral_abs
    _ ≤ ∫ t in s, A * W t :=
      setIntegral_mono_on hg.abs ((hWi.mono_set hsa).const_mul A) hs
        (fun t ht => by rw [hW_eq (ha.trans (hsa ht).le)]; exact h t ht)
    _ = A * (∫ t in s, W t) := integral_const_mul A W
    _ ≤ A * c := mul_le_mul_of_nonneg_left
      ((setIntegral_mono_set hWi (Filter.Eventually.of_forall hW_nonneg)
        hsa.eventuallySubset).trans hWle) hA

/-- Forcing on any positive scale `c ≤ b` yields decay on the observation scale `b`,
with an integral bound proportional to `c` and uniform in the spectral scale `r`. -/
theorem exists_abs_heat_source_integrals_le_of_time_decay (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ℝ → Space → ℝ} {r b c a x M : ℝ} (y : UnitSphere),
      0 < r → 1 ≤ b → 0 < c → c ≤ b → 0 ≤ a → a ≤ x →
      (∀ t ≥ a, Continuous (f t)) →
      (∀ t ≥ a, ∀ z : UnitSphere, |f t (z : Space)| ≤ M * ((1 + t / c) ^ (j + 2))⁻¹) →
      let F := fun t => ∑' l : ℕ, heatModeForwardIntegrand (zonalEigen r l) b x
        (heatSourceMode f y l) t
      let B := fun t => ∑' l : ℕ, heatModeBackwardIntegrand (zonalEigen r l) b x
        (heatSourceMode f y l) t
      IntegrableOn F (Ioc a x) → IntegrableOn B (Ioi x) →
      |(∫ t in Ioc a x, F t) - ∫ t in Ioi x, B t| ≤ C * M * c * ((1 + x / b) ^ j)⁻¹ := by
  obtain ⟨C₁, hC₁, hforward⟩ := exists_abs_tsum_forward_heatSourceMode_le j
  obtain ⟨C₂, hC₂, hbackward⟩ := exists_abs_tsum_backward_heatSourceMode_le
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, ?_⟩
  intro f r b c a x M y hr hb hc hcb ha hax hf hdecay F B hFi hBi
  have hx := ha.trans hax
  have hb' := zero_lt_one.trans_le hb
  have hv := zero_lt_one.trans_le (one_le_heat_time_weight hb' hx)
  have hM : 0 ≤ M :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hdecay a le_rfl y))
      (inv_pos.mpr (pow_pos (zero_lt_one.trans_le (one_le_heat_time_weight hc ha)) _))
  have hF (t : ℝ) (ht : t ∈ Ioo a x) :
      |F t| ≤ (C₁ * M * ((1 + x / b) ^ j)⁻¹) * ((1 + t / c) ^ 2)⁻¹ := by
    have ht₀ := ha.trans ht.1.le
    have hu := zero_lt_one.trans_le (one_le_heat_time_weight hc ht₀)
    have hratio : (b + t) / (b + x) ≤ (1 + t / c) / (1 + x / b) := by
      rw [show (b + t) / (b + x) = (1 + t / b) / (1 + x / b) by
        field_simp [hb'.ne', hv.ne', (add_pos_of_pos_of_nonneg hb' hx).ne']]
      exact div_le_div_of_nonneg_right (heat_time_weight_le hc hcb ht₀) hv.le
    have hratio₀ : 0 ≤ (b + t) / (b + x) :=
      div_nonneg (add_nonneg hb'.le ht₀) (add_nonneg hb'.le hx)
    calc
      |F t| ≤ C₁ * (M * ((1 + t / c) ^ (j + 2))⁻¹) * ((b + t) / (b + x)) ^ j := by
        simpa only [F, heatModeForwardIntegrand] using
          hforward hr (add_pos_of_pos_of_nonneg hb' ht₀) ht.2
            ((hf t ht.1.le).comp continuous_subtypeVal) (hdecay t ht.1.le) y
      _ ≤ C₁ * (M * ((1 + t / c) ^ (j + 2))⁻¹) * ((1 + t / c) / (1 + x / b)) ^ j :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hratio₀ hratio j) (by positivity)
      _ = _ := by
        rw [pow_add, div_pow]
        field_simp [hu.ne', pow_ne_zero j hu.ne', pow_ne_zero j hv.ne']
  have hB (t : ℝ) (ht : t ∈ Ioi x) :
      |B t| ≤ (C₂ * M * ((1 + x / b) ^ j)⁻¹) * ((1 + t / c) ^ 2)⁻¹ := by
    have hat := hax.trans ht.le
    have hweight : 1 + x / b ≤ 1 + t / c :=
      (heat_time_weight_le hc hcb hx).trans
        (add_le_add le_rfl (div_le_div_of_nonneg_right ht.le hc.le))
    have hinv := inv_anti₀ (pow_pos hv j) (pow_le_pow_left₀ hv.le hweight j)
    calc
      |B t| ≤ C₂ * (M * ((1 + t / c) ^ (j + 2))⁻¹) := by
        simpa only [B, heatModeBackwardIntegrand] using
          hbackward (hf t hat) hr hb hx ht.le (hdecay t hat) y
      _ = (C₂ * M * ((1 + t / c) ^ j)⁻¹) * ((1 + t / c) ^ 2)⁻¹ := by
        rw [pow_add, mul_inv]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hinv (mul_nonneg hC₂ hM)) (by positivity)
  have hFi' : IntegrableOn F (Ioo a x) :=
    hFi.mono_set (fun _ ht => ⟨ht.1, ht.2.le⟩)
  have hFint := abs_setIntegral_le_of_inverse_square ha hc (by positivity)
    measurableSet_Ioo (fun _ ht => ht.1) hFi' hF
  have hBint := abs_setIntegral_le_of_inverse_square ha hc (by positivity)
    measurableSet_Ioi (Ioi_subset_Ioi hax) hBi hB
  rw [integral_Ioc_eq_integral_Ioo]
  calc
    _ ≤ |∫ t in Ioo a x, F t| + |∫ t in Ioi x, B t| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (∫ t in Ioo a x, F t) (-(∫ t in Ioi x, B t))
    _ ≤ _ := (add_le_add hFint hBint).trans_eq (by ring)

/-- Time decay at scale `b` gives a uniform bound with the prefactor `b`. -/
theorem exists_abs_heat_source_integrals_le_of_scaled_time_decay (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ℝ → Space → ℝ} {r b a x M : ℝ} (y : UnitSphere),
      0 < r → 1 ≤ b → 0 ≤ a → a ≤ x →
      (∀ t ≥ a, Continuous (f t)) →
      (∀ t ≥ a, ∀ z : UnitSphere, |f t (z : Space)| ≤ M * ((1 + t / b) ^ (j + 2))⁻¹) →
      let F := fun t => ∑' l : ℕ, heatModeForwardIntegrand (zonalEigen r l) b x
        (heatSourceMode f y l) t
      let B := fun t => ∑' l : ℕ, heatModeBackwardIntegrand (zonalEigen r l) b x
        (heatSourceMode f y l) t
      IntegrableOn F (Ioc a x) → IntegrableOn B (Ioi x) →
      |(∫ t in Ioc a x, F t) - ∫ t in Ioi x, B t| ≤ C * M * b * ((1 + x / b) ^ j)⁻¹ := by
  obtain ⟨C, hC, h⟩ := exists_abs_heat_source_integrals_le_of_time_decay j
  exact ⟨C, hC, fun y hr hb => h y hr hb (zero_lt_one.trans_le hb) le_rfl⟩

/-- Unit-scale forcing yields decay on scale `b` with a uniform prefactor. -/
theorem exists_abs_heat_source_integrals_le_of_unit_time_decay (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ℝ → Space → ℝ} {r b a x M : ℝ} (y : UnitSphere),
      0 < r → 1 ≤ b → 0 ≤ a → a ≤ x →
      (∀ t ≥ a, Continuous (f t)) →
      (∀ t ≥ a, ∀ z : UnitSphere, |f t (z : Space)| ≤ M * ((1 + t) ^ (j + 2))⁻¹) →
      let F := fun t => ∑' l : ℕ, heatModeForwardIntegrand (zonalEigen r l) b x
        (heatSourceMode f y l) t
      let B := fun t => ∑' l : ℕ, heatModeBackwardIntegrand (zonalEigen r l) b x
        (heatSourceMode f y l) t
      IntegrableOn F (Ioc a x) → IntegrableOn B (Ioi x) →
      |(∫ t in Ioc a x, F t) - ∫ t in Ioi x, B t| ≤ C * M * ((1 + x / b) ^ j)⁻¹ := by
  obtain ⟨C, hC, h⟩ := exists_abs_heat_source_integrals_le_of_time_decay j
  refine ⟨C, hC, ?_⟩
  intro f r b a x M y hr hb ha hax hf hdecay F B hF hB
  simpa only [mul_one] using
    h y hr hb zero_lt_one hb ha hax hf (by simpa only [div_one] using hdecay) hF hB

end NLW

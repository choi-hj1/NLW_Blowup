module

public import NLW.Cauchy.Clip
public import NLW.Cauchy.ConeUniqueness
public import NLW.Cauchy.FreeWave
import Mathlib.Tactic.Linarith

/-! # Exterior vanishing and uniqueness for mild power waves -/

public section

open Function MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff

namespace NLW

/-- The ordinary power Duhamel equation on a half-open forward time slab. -/
@[expose] def IsPowerMildBefore (p : ℕ) (g : ℝ → Space → ℝ) (a : ℝ)
    (u : (ℝ × Space) →ᵇ ℝ) : Prop :=
  ∀ t ∈ Ico (0 : ℝ) a, ∀ x : Space,
    u (t, x) = g t x - t ^ 2 * ∫ s in Ioc (0 : ℝ) 1, (1 - s) *
      ∫ η : UnitSphere, u (s * t, x + ((1 - s) * t) • (η : Space)) ^ p ∂sphereProb

private theorem integral_clipPower_eq_pow (p : ℕ) {R : ℝ} {u : (ℝ × Space) →ᵇ ℝ}
    {t : ℝ} {x : Space} (h : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ y : Space, |u (s * t, y)| ≤ R) :
    (∫ s in Ioc (0 : ℝ) 1, (1 - s) *
        ∫ η : UnitSphere, clipPower p R (u (s * t, x + ((1 - s) * t) • (η : Space))) ∂sphereProb) =
      ∫ s in Ioc (0 : ℝ) 1, (1 - s) *
        ∫ η : UnitSphere, u (s * t, x + ((1 - s) * t) • (η : Space)) ^ p ∂sphereProb := by
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs => congrArg ((1 - s) * ·) ?_
  exact integral_congr_ae (Filter.Eventually.of_forall fun η =>
    clipPower_eq_pow_of_abs_le p (h s hs (x + ((1 - s) * t) • (η : Space))))

/-- A clipped mild wave is an ordinary mild wave until it leaves the interval
where clipping preserves the power. -/
theorem IsMildOn.isPowerMildBefore_of_abs_le {p : ℕ} {g : ℝ → Space → ℝ}
    {a b R : ℝ} {u : (ℝ × Space) →ᵇ ℝ} (hu : IsMildOn (clipPower p R) g b u)
    (hab : a ≤ b) (hbound : ∀ t ∈ Ico (0 : ℝ) a, ∀ x : Space, |u (t, x)| ≤ R) :
    IsPowerMildBefore p g a u := by
  intro t ht x
  have heq := hu t ⟨ht.1, ht.2.le.trans hab⟩ x
  rw [integral_clipPower_eq_pow p (fun s hs y =>
    hbound (s * t) ⟨mul_nonneg hs.1.le ht.1, (mul_le_of_le_one_left ht.1 hs.2).trans_lt ht.2⟩ y)]
    at heq
  exact heq

/-- On every closed subinterval strictly inside its time slab, an ordinary
mild wave also solves the equation clipped at any radius bounding the field. -/
theorem IsPowerMildBefore.isMildOn_clipPower_of_norm_le {p : ℕ} {g : ℝ → Space → ℝ}
    {a b R : ℝ} {u : (ℝ × Space) →ᵇ ℝ} (hu : IsPowerMildBefore p g a u)
    (hba : b < a) (hR : ‖u‖ ≤ R) : IsMildOn (clipPower p R) g b u := by
  intro t ht x
  rw [integral_clipPower_eq_pow p (fun s _ y => (u.norm_coe_le_norm (s * t, y)).trans hR)]
  exact hu t ⟨ht.1, ht.2.trans_lt hba⟩ x

/-- Two ordinary mild waves with a common continuous free term agree wherever
their forward time intervals overlap. -/
theorem power_mild_eq_on_overlap {p : ℕ} {g : ℝ → Space → ℝ} {a a' : ℝ}
    {u v : (ℝ × Space) →ᵇ ℝ} (hu : IsPowerMildBefore p g a u)
    (hv : IsPowerMildBefore p g a' v) (hg : Continuous (uncurry g)) {t : ℝ}
    (ht : t ∈ Ico 0 a) (ht' : t ∈ Ico 0 a') (x : Space) : u (t, x) = v (t, x) := by
  let R := max ‖u‖ ‖v‖
  have hR : 0 ≤ R := (norm_nonneg u).trans (le_max_left _ _)
  exact mild_eq_at_tip_of_eq_free_on_cone
    (hu.isMildOn_clipPower_of_norm_le ht.2 (le_max_left _ _ : ‖u‖ ≤ R))
    (hv.isMildOn_clipPower_of_norm_le ht'.2 (le_max_right _ _ : ‖v‖ ≤ R))
    (continuous_clipPower p R) hg hg (abs_clipPower_sub_clipPower_le p hR)
    (q := (t, x)) ⟨ht.1, le_rfl⟩ (fun _ => rfl)

/-- If the free term vanishes outside the expanding spatial radius and the
nonlinearity vanishes at zero, the mild wave vanishes in the same exterior. -/
theorem mild_eq_zero_of_norm_gt {N : ℝ → ℝ} {g : ℝ → Space → ℝ}
    {A b L : ℝ} {u : (ℝ × Space) →ᵇ ℝ} (hu : IsMildOn N g b u)
    (hN : Continuous N) (hg : Continuous (uncurry g)) (hN0 : N 0 = 0)
    (hLip : ∀ r s : ℝ, |N r - N s| ≤ L * |r - s|)
    (hfree : ∀ t x, A + |t| < ‖x‖ → g t x = 0) {t : ℝ} {x : Space}
    (ht : t ∈ Icc 0 b) (hfar : A + t < ‖x‖) : u (t, x) = 0 := by
  have hzero : IsMildOn N (fun _ _ => 0) b (0 : (ℝ × Space) →ᵇ ℝ) := by
    intro r hr y
    simp only [zero_apply, hN0, integral_zero, mul_zero, sub_zero]
  have hcone (z : UnitCone) : g (t * z.val.1) (x + t • z.val.2) = 0 := by
    apply hfree
    rw [abs_of_nonneg (mul_nonneg ht.1 z.property.1)]
    have hshift : ‖t • z.val.2‖ ≤ t - t * z.val.1 := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      calc
        _ ≤ t * (1 - z.val.1) := mul_le_mul_of_nonneg_left z.property.2.2 ht.1
        _ = _ := by rw [mul_sub, mul_one]
    have htri : ‖x‖ ≤ ‖x + t • z.val.2‖ + ‖t • z.val.2‖ := by
      simpa only [add_sub_cancel_right] using norm_sub_le (x + t • z.val.2) (t • z.val.2)
    linarith only [hfar, hshift, htri]
  simpa only [zero_apply] using mild_eq_at_tip_of_eq_free_on_cone
    hu hzero hN hg continuous_const hLip (q := (t, x)) ht hcone

/-- A clipped power wave vanishes outside the free wave's expanding support,
in particular outside the radius `A + b` throughout the slab `[0,b]`. -/
theorem clipped_mild_eq_zero_of_norm_gt {p : ℕ} (hp : 1 ≤ p) {R A b : ℝ} (hR : 0 ≤ R)
    {u₀ u₁ : Space → ℝ} (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
    {u : (ℝ × Space) →ᵇ ℝ}
    (hu : IsMildOn (clipPower p R) (freeWave u₀ u₁) b u)
    (hfree : ∀ t x, A + |t| < ‖x‖ → freeWave u₀ u₁ t x = 0)
    {t : ℝ} {x : Space} (ht : t ∈ Icc 0 b) (hfar : A + b < ‖x‖) : u (t, x) = 0 := by
  have hN0 : clipPower p R 0 = 0 := by
    rw [clipPower_eq_pow_of_abs_le p (by simpa only [abs_zero] using hR), zero_pow (Nat.ne_of_gt hp)]
  exact mild_eq_zero_of_norm_gt hu (continuous_clipPower p R)
    (freeWave_smooth_wave_data hu₀ hu₁).1.continuous hN0
    (abs_clipPower_sub_clipPower_le p hR) hfree ht ((add_le_add le_rfl ht.2).trans_lt hfar)

end NLW

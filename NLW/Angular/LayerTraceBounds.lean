module

public import NLW.Angular.LayerRoot
public import NLW.Angular.LayerRecursion
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import NLW.Angular.LayerPotential
import NLW.Angular.LayerTaper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite departure-layer traces

The velocity truncation has constant term the logarithmic layer root. Its
potential is the exact primitive from the finite left endpoint. The missing
inward tail and the integral of the higher-order terms are estimated separately.
-/

public section

open Finset MeasureTheory Set
open scoped Interval

namespace NLW

/-- Velocity truncation with degrees zero through `n`. -/
@[expose] noncomputable def layerVelocityTruncation (n : ℕ) (ε : ℝ)
    (u : ℕ → ℝ → ℝ) (r : ℝ) : ℝ :=
  u 0 r + ε * ∑ j ∈ range n, ε ^ j * u (j + 1) r

/-- Potential obtained by integrating the full product with the graph speed. -/
@[expose] noncomputable def layerPotentialTruncation (n : ℕ) (ε a : ℝ)
    (d₁ : ℝ → ℝ) (u : ℕ → ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ t in a..r, (1 + ε * d₁ t) * layerVelocityTruncation n ε u t / 2

/-- The primitive has exactly zero value at the left endpoint. -/
theorem layerPotentialTruncation_at_left (n : ℕ) (ε a : ℝ)
    (d₁ : ℝ → ℝ) (u : ℕ → ℝ → ℝ) :
    layerPotentialTruncation n ε a d₁ u a = 0 := by
  simp only [layerPotentialTruncation, intervalIntegral.integral_same]

private theorem continuous_layerVelocityTruncation {n : ℕ} {ε : ℝ}
    {u : ℕ → ℝ → ℝ} (hu : ∀ j ≤ n, Continuous (u j)) :
    Continuous (layerVelocityTruncation n ε u) := by
  unfold layerVelocityTruncation
  exact (hu 0 (Nat.zero_le _)).add (continuous_const.mul
    (continuous_finsetSum _ fun j hj ↦ continuous_const.mul
      (hu (j + 1) (Nat.succ_le_of_lt (mem_range.mp hj)))))

private theorem continuous_layer_integrand {n : ℕ} {ε : ℝ}
    {u : ℕ → ℝ → ℝ} {d₁ : ℝ → ℝ} (hd : Continuous d₁)
    (hu : ∀ j ≤ n, Continuous (u j)) :
    Continuous (fun t ↦ (1 + ε * d₁ t) * layerVelocityTruncation n ε u t / 2) := by
  have hv := continuous_layerVelocityTruncation (ε := ε) hu
  fun_prop

/-- On any interval of continuity the exact primitive satisfies the layer's
radial potential equation. -/
theorem hasDerivAt_layerPotentialTruncation {n : ℕ} {ε a r : ℝ}
    {d₁ : ℝ → ℝ} {u : ℕ → ℝ → ℝ}
    (hd : Continuous d₁) (hu : ∀ j ≤ n, Continuous (u j)) :
    HasDerivAt (layerPotentialTruncation n ε a d₁ u)
      ((1 + ε * d₁ r) * layerVelocityTruncation n ε u r / 2) r := by
  have hc := continuous_layer_integrand (ε := ε) hd hu
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a r)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private theorem abs_layer_velocity_higher_le {n : ℕ} {ε r W : ℝ}
    {u : ℕ → ℝ → ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hb : ∀ j ∈ range n, |u (j + 1) r| ≤ W) :
    |∑ j ∈ range n, ε ^ j * u (j + 1) r| ≤ (n : ℝ) * W := by
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∑ j ∈ range n, W := by
      apply norm_sum_le_of_le
      intro j hj
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hε _)]
      exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hε hε₁)
        (abs_nonneg _)).trans (by simpa only [one_mul] using hb j hj)
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]

/-- The graph-speed correction and the velocity truncation error carry one
explicit power of the expansion parameter in the potential integrand. -/
theorem abs_layer_integrand_sub_le {n : ℕ} {ε r W D : ℝ}
    {u : ℕ → ℝ → ℝ} {d₁ : ℝ → ℝ}
    (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hD : |d₁ r| ≤ D)
    (hu : ∀ j ≤ n, |u j r| ≤ W) :
    |(1 + ε * d₁ r) * layerVelocityTruncation n ε u r / 2 - u 0 r / 2| ≤
      ε * (((n : ℝ) + D * (1 + n)) * W / 2) := by
  have hDn := (abs_nonneg _).trans hD
  have hh := abs_layer_velocity_higher_le hε hε₁
    (fun j hj ↦ hu (j + 1) (Nat.succ_le_of_lt (mem_range.mp hj)))
  have hv : |layerVelocityTruncation n ε u r| ≤ (1 + (n : ℝ)) * W := by
    calc
      _ ≤ |u 0 r| + |ε * ∑ j ∈ range n, ε ^ j * u (j + 1) r| := abs_add_le _ _
      _ ≤ W + (n : ℝ) * W := by
        rw [abs_mul, abs_of_nonneg hε]
        exact add_le_add (hu 0 (Nat.zero_le _))
          ((mul_le_mul_of_nonneg_right hε₁ (abs_nonneg _)).trans (by simpa only [one_mul] using hh))
      _ = _ := by ring
  have he :
      (1 + ε * d₁ r) * layerVelocityTruncation n ε u r / 2 - u 0 r / 2 =
        ε * ((∑ j ∈ range n, ε ^ j * u (j + 1) r) +
          d₁ r * layerVelocityTruncation n ε u r) / 2 := by
    unfold layerVelocityTruncation
    ring
  rw [he, abs_div, abs_mul, abs_of_nonneg hε, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hε
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ |∑ j ∈ range n, ε ^ j * u (j + 1) r| + |d₁ r * layerVelocityTruncation n ε u r| :=
      abs_add_le _ _
    _ ≤ (n : ℝ) * W + D * ((1 + (n : ℝ)) * W) := by
      rw [abs_mul]
      exact add_le_add hh (mul_le_mul hD hv (abs_nonneg _) hDn)
    _ = _ := by ring

/-- A polynomial-exponential bound on a finite inward interval integrates
uniformly in its left endpoint. This also applies to normed-space-valued
coefficient derivatives. -/
theorem norm_intervalIntegral_layer_left_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Γmax : ℝ} (hΓmax : 0 < Γmax) (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {a Γ A : ℝ} {f : ℝ → V},
      a ≤ 0 → 0 < Γ → Γ ≤ Γmax → 0 ≤ A →
      (∀ t ∈ Icc a 0, ‖f t‖ ≤ A * (1 + |t|) ^ k * Real.exp (t / Γ)) →
      ‖∫ t in a..0, f t‖ ≤ K * A := by
  obtain ⟨K, hK, h⟩ := norm_integral_Iic_layer_le (V := ℝ) hΓmax k
  refine ⟨K, hK, ?_⟩
  intro a Γ A f ha hΓ hΓle hA hf
  let g : ℝ → ℝ := fun t ↦ A * (1 + |t|) ^ k * Real.exp (t / Γ)
  have hc : Continuous g := by unfold g; fun_prop
  have hg (t : ℝ) : 0 ≤ g t := by dsimp [g]; positivity
  have hgi := integrableOn_layerPotential_integrand (r := 0) hA hΓ
    hc.aestronglyMeasurable (fun t _ ↦ (Real.norm_of_nonneg (hg t)).le)
  have htotal := h (r := 0) hA hΓ hΓle hc.aestronglyMeasurable
    (fun t _ ↦ (Real.norm_of_nonneg (hg t)).le)
  simp only [abs_zero, add_zero, one_pow, mul_one, zero_div, Real.exp_zero] at htotal
  calc
    _ ≤ ∫ t in a..0, g t := intervalIntegral.norm_integral_le_of_norm_le ha
      (Filter.Eventually.of_forall fun t ht ↦ hf t ⟨ht.1.le, ht.2⟩)
      (hc.intervalIntegrable _ _)
    _ ≤ ∫ t in Iic (0 : ℝ), g t := by
      rw [intervalIntegral.integral_of_le ha]
      exact setIntegral_mono_set hgi (Filter.Eventually.of_forall hg)
        (Filter.Eventually.of_forall fun _ ht ↦ ht.2)
    _ ≤ _ := (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using htotal)

/-- The inward-normalized leading potential loses exactly its value at the
left endpoint when the lower integration limit is moved there. -/
theorem integral_half_layer_root_eq_primitive_sub {Γ a r : ℝ} (hΓ : 0 < Γ) :
    (∫ t in a..r, layerRoot Γ t / 2) = layerPrimitive Γ r - layerPrimitive Γ a := by
  have hc : Continuous (fun t ↦ layerRoot Γ t / 2) :=
    continuous_iff_continuousAt.mpr fun _ ↦
      ((hasDerivAt_layer_root hΓ).div_const 2).continuousAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ _ ↦ hasDerivAt_layer_primitive hΓ) (hc.intervalIntegrable _ _)

/-- Converting a left-endpoint polynomial-exponential estimate into an
`ε` bound, uniformly under the upper bound on the layer parameter. -/
theorem exists_layer_log_endpoint_bound {M Γmax : ℝ} (hM : 0 < M) (hΓmax : 0 < Γmax)
    (hslack : 1 < M / Γmax) (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ε Γ : ℝ}, 0 < ε → ε ≤ 1 → 0 < Γ → Γ ≤ Γmax →
      let a := -M * Real.log ε⁻¹
      (1 + |a|) ^ k * Real.exp (a / Γ) ≤ K * ε := by
  obtain ⟨K, hK, hb⟩ := exists_bound_layer_tail (k : ℝ) 0 1 M Γmax 0 hM hΓmax
    (by simpa only [zero_add] using hslack)
  refine ⟨K, hK, ?_⟩
  intro ε Γ hε hε₁ hΓ hΓle a
  have ha : a ≤ 0 := by
    dsimp [a]
    rw [Real.log_inv, neg_mul_neg]
    exact mul_nonpos_of_nonneg_of_nonpos hM.le (Real.log_nonpos hε.le hε₁)
  simpa only [neg_zero, Real.rpow_zero, one_mul, Real.rpow_natCast, Real.rpow_one] using
    hb hε hε₁ hΓ hΓle ha (by change a ≤ a + 0; rw [add_zero])

/-- A polynomial-exponential coefficient bound gives an order-`ε` bound
for its discarded half-line integral. The estimate is uniform in the
coefficient and applies to normed-space-valued spatial jets. -/
theorem exists_layer_integral_log_endpoint_bound {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {M Γmax : ℝ}
    (hM : 0 < M) (hΓmax : 0 < Γmax) (hslack : 1 < M / Γmax) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε Γ A : ℝ} {f : ℝ → V},
      0 < ε → ε ≤ 1 → 0 < Γ → Γ ≤ Γmax → 0 ≤ A →
      let a := -M * Real.log ε⁻¹
      AEStronglyMeasurable f (volume.restrict (Iic a)) →
      (∀ t ≤ a, ‖f t‖ ≤ A * (1 + |t|) ^ k * Real.exp (t / Γ)) →
      ‖∫ t in Iic a, f t‖ ≤ C * A * ε := by
  obtain ⟨K, hK, hbound⟩ := norm_integral_Iic_layer_le (V := V) hΓmax k
  obtain ⟨L, hL, hend⟩ := exists_layer_log_endpoint_bound hM hΓmax hslack k
  refine ⟨K * L, mul_nonneg hK.le hL, ?_⟩
  intro ε Γ A f hε hε₁ hΓ hΓle hA a hm hf
  calc
    _ ≤ K * A * (1 + |a|) ^ k * Real.exp (a / Γ) := hbound hA hΓ hΓle hm hf
    _ = (K * A) * ((1 + |a|) ^ k * Real.exp (a / Γ)) := mul_assoc _ _ _
    _ ≤ (K * A) * (L * ε) :=
      mul_le_mul_of_nonneg_left (hend hε hε₁ hΓ hΓle) (mul_nonneg hK.le hA)
    _ = _ := by ring

/-- The actual leading primitive's discarded value is of order `ε` at the
logarithmic endpoint. -/
theorem exists_layer_primitive_log_endpoint_bound {M Γmax : ℝ}
    (hM : 0 < M) (hΓmax : 0 < Γmax) (hslack : 1 < M / Γmax) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ε Γ : ℝ}, 0 < ε → ε ≤ 1 → 0 < Γ → Γ ≤ Γmax →
      |layerPrimitive Γ (-M * Real.log ε⁻¹)| ≤ K * ε := by
  obtain ⟨K, hK, hb⟩ := exists_layer_log_endpoint_bound hM hΓmax hslack 0
  refine ⟨(1 / 4 + Γmax / 2) * K, by positivity, ?_⟩
  intro ε Γ hε hε₁ hΓ hΓle
  let a := -M * Real.log ε⁻¹
  have ha : a ≤ 0 := by
    dsimp [a]
    rw [Real.log_inv, neg_mul_neg]
    exact mul_nonpos_of_nonneg_of_nonpos hM.le (Real.log_nonpos hε.le hε₁)
  have hu := layer_root_le_exp (r := a) hΓ
  have hpos := (layer_root_pos (r := a) hΓ).le
  have hu₁ : layerRoot Γ a ≤ 1 := hu.trans (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg ha hΓ.le))
  have htail : Real.exp (a / Γ) ≤ K * ε := by
    simpa only [pow_zero, one_mul] using hb hε hε₁ hΓ hΓle
  change |layerPrimitive Γ a| ≤ _
  rw [layerPrimitive, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (1 / 4 + Γmax / 2) * layerRoot Γ a := by
      have hs := mul_le_mul_of_nonneg_left hu₁ hpos
      have hg := mul_le_mul_of_nonneg_right hΓle hpos
      nlinarith only [hs, hg]
    _ ≤ (1 / 4 + Γmax / 2) * (K * ε) :=
      mul_le_mul_of_nonneg_left (hu.trans htail) (by positivity)
    _ = _ := by ring

/-- The trace estimate (4.13) on finite intervals. The velocity coefficients have a common
compact-interval bound and a common inward polynomial-exponential bound. The graph-speed coefficient
may grow polynomially on the inward interval. The constant is independent of the logarithmic
endpoint, the coefficients within these budgets, and `ε`. -/
theorem exists_layer_trace_bounds (n p q : ℕ) {M Γmax R₀ A D : ℝ}
    (hM : 0 < M) (hΓmax : 0 < Γmax) (hslack : 1 < M / Γmax)
    (hA : 0 ≤ A) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {ε Γ : ℝ} {u : ℕ → ℝ → ℝ} {d₁ Rin Gin : ℝ → ℝ},
        0 < ε → ε ≤ 1 → 0 < Γ → Γ ≤ Γmax →
        u 0 = layerRoot Γ →
        (∀ j ≤ n, ∀ t ∈ Icc 0 R₀, |u j t| ≤ A) →
        (∀ t ∈ Icc 0 R₀, |d₁ t| ≤ D) →
        let a := -M * Real.log ε⁻¹
        (∀ j ≤ n, ContinuousOn (u j) (Icc a R₀)) → ContinuousOn d₁ (Icc a R₀) →
        (∀ j ≤ n, ∀ t ∈ Icc a 0,
          |u j t| ≤ A * (1 + |t|) ^ p * Real.exp (t / Γ)) →
        (∀ t ∈ Icc a 0, |d₁ t| ≤ D * (1 + |t|) ^ q) →
        ∀ r ∈ Icc 0 R₀,
          |(Rin r - ε ^ 2 * layerVelocityTruncation n ε u r) -
            (Rin r - ε ^ 2 * layerRoot Γ r)| ≤ C * ε ^ 3 ∧
          |(Gin r + ε ^ 4 * layerPotentialTruncation n ε a d₁ u r) -
            (Gin r + ε ^ 4 * layerPrimitive Γ r)| ≤ C * ε ^ 5 := by
  obtain ⟨K, hK, hleft⟩ := norm_intervalIntegral_layer_left_le (V := ℝ) hΓmax (p + q)
  obtain ⟨L, hL, htail⟩ := exists_layer_primitive_log_endpoint_bound hM hΓmax hslack
  let B := ((n : ℝ) + D * (1 + n)) * A / 2
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨max ((n : ℝ) * A) ((K + R₀) * B + L), by positivity, ?_⟩
  intro ε Γ u d₁ Rin Gin hε hε₁ hΓ hΓle hu₀ hup hdp a hu hd hun hdn r hr
  have ha : a ≤ 0 := by
    dsimp [a]
    rw [Real.log_inv, neg_mul_neg]
    exact mul_nonpos_of_nonneg_of_nonpos hM.le (Real.log_nonpos hε.le hε₁)
  have hv := abs_layer_velocity_higher_le hε.le hε₁
    (fun j hj ↦ hup (j + 1) (Nat.succ_le_of_lt (mem_range.mp hj)) r hr)
  have hvel : |layerVelocityTruncation n ε u r - layerRoot Γ r| ≤ ε * ((n : ℝ) * A) := by
    rw [layerVelocityTruncation, ← hu₀, add_sub_cancel_left, abs_mul, abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left hv hε.le
  let f : ℝ → ℝ := fun t ↦
    (1 + ε * d₁ t) * layerVelocityTruncation n ε u t / 2 - u 0 t / 2
  have hvOn : ContinuousOn (layerVelocityTruncation n ε u) (Icc a R₀) := by
    unfold layerVelocityTruncation
    exact (hu 0 (Nat.zero_le _)).add (continuousOn_const.mul
      (continuousOn_finsetSum _ fun j hj ↦ continuousOn_const.mul
        (hu (j + 1) (Nat.succ_le_of_lt (mem_range.mp hj)))))
  have hi : ContinuousOn (fun t ↦ (1 + ε * d₁ t) * layerVelocityTruncation n ε u t / 2)
      (Icc a R₀) :=
    ((continuousOn_const.add (continuousOn_const.mul hd)).mul hvOn).div_const _
  have hc : ContinuousOn f (Icc a R₀) := hi.sub ((hu 0 (Nat.zero_le _)).div_const _)
  have hseg {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ R₀) :
      uIcc s t ⊆ Icc a R₀ := by
    rw [uIcc_of_le hst]
    exact Icc_subset_Icc hs ht
  have hfp (t : ℝ) (ht : t ∈ Icc 0 R₀) : ‖f t‖ ≤ ε * B := by
    rw [Real.norm_eq_abs]
    exact abs_layer_integrand_sub_le hε.le hε₁ (hdp t ht) (fun j hj ↦ hup j hj t ht)
  have hfn (t : ℝ) (ht : t ∈ Icc a 0) :
      ‖f t‖ ≤ (ε * B) * (1 + |t|) ^ (p + q) * Real.exp (t / Γ) := by
    have h1 : 1 ≤ (1 + |t|) ^ q := one_le_pow₀ (by linarith only [abs_nonneg t])
    have hn : (n : ℝ) ≤ (n : ℝ) * (1 + |t|) ^ q := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
    rw [Real.norm_eq_abs]
    refine (abs_layer_integrand_sub_le hε.le hε₁ (hdn t ht)
      (fun j hj ↦ hun j hj t ht)).trans ?_
    calc
      _ ≤ ε * ((((n : ℝ) + D * (1 + n)) * (1 + |t|) ^ q) *
          (A * (1 + |t|) ^ p * Real.exp (t / Γ)) / 2) := by
        gcongr
        rw [add_mul]
        calc
          _ ≤ (n : ℝ) * (1 + |t|) ^ q + D * (1 + |t|) ^ q * (1 + n) :=
            add_le_add_left hn _
          _ = _ := by ring
      _ = _ := by rw [pow_add]; unfold B; ring
  have hin := hleft ha hΓ hΓle (mul_nonneg hε.le hB) hfn
  have hout : ‖∫ t in (0 : ℝ)..r, f t‖ ≤ (ε * B) * R₀ := by
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε * B) ?_).trans
    · rw [sub_zero, abs_of_nonneg hr.1]
      exact mul_le_mul_of_nonneg_left hr.2 (mul_nonneg hε.le hB)
    · intro t ht
      rw [uIoc_of_le hr.1] at ht
      exact hfp t ⟨ht.1.le, ht.2.trans hr.2⟩
  have hcompare :
      layerPotentialTruncation n ε a d₁ u r - layerPrimitive Γ r =
        (∫ t in a..r, f t) - layerPrimitive Γ a := by
    have hs := intervalIntegral.integral_sub (μ := volume)
      ((hi.mono (hseg le_rfl (ha.trans hr.1) hr.2)).intervalIntegrable)
      ((((hu 0 (Nat.zero_le _)).div_const (2 : ℝ)).mono
        (hseg le_rfl (ha.trans hr.1) hr.2)).intervalIntegrable)
    change (∫ t in a..r, f t) = layerPotentialTruncation n ε a d₁ u r -
      (∫ t in a..r, u 0 t / 2) at hs
    rw [hu₀, integral_half_layer_root_eq_primitive_sub hΓ] at hs
    rw [hs]
    ring
  have hpot : |layerPotentialTruncation n ε a d₁ u r - layerPrimitive Γ r| ≤
      ε * ((K + R₀) * B + L) := by
    rw [hcompare, ← intervalIntegral.integral_add_adjacent_intervals
      ((hc.mono (hseg le_rfl ha (hr.1.trans hr.2))).intervalIntegrable)
      ((hc.mono (hseg ha hr.1 hr.2)).intervalIntegrable)]
    calc
      _ ≤ |(∫ t in a..0, f t) + (∫ t in (0 : ℝ)..r, f t)| + |layerPrimitive Γ a| :=
        abs_sub _ _
      _ ≤ (K * (ε * B) + (ε * B) * R₀) + L * ε := by
        apply add_le_add _ (htail hε hε₁ hΓ hΓle)
        exact (abs_add_le _ _).trans (by simpa only [Real.norm_eq_abs] using add_le_add hin hout)
      _ = _ := by ring
  constructor
  · rw [show Rin r - ε ^ 2 * layerVelocityTruncation n ε u r -
        (Rin r - ε ^ 2 * layerRoot Γ r) =
          -(ε ^ 2 * (layerVelocityTruncation n ε u r - layerRoot Γ r)) by ring,
      abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ε)]
    calc
      _ ≤ ε ^ 2 * (ε * ((n : ℝ) * A)) := mul_le_mul_of_nonneg_left hvel (sq_nonneg ε)
      _ = ((n : ℝ) * A) * ε ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hε.le _)
  · rw [show Gin r + ε ^ 4 * layerPotentialTruncation n ε a d₁ u r -
        (Gin r + ε ^ 4 * layerPrimitive Γ r) =
          ε ^ 4 * (layerPotentialTruncation n ε a d₁ u r - layerPrimitive Γ r) by ring,
      abs_mul, abs_of_nonneg (pow_nonneg hε.le 4)]
    calc
      _ ≤ ε ^ 4 * (ε * ((K + R₀) * B + L)) :=
        mul_le_mul_of_nonneg_left hpot (pow_nonneg hε.le _)
      _ = ((K + R₀) * B + L) * ε ^ 5 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hε.le _)

/-- The shifted form of the truncation agrees with the usual finite sum. -/
theorem layerVelocityTruncation_eq_sum (n : ℕ) (ε : ℝ) (u : ℕ → ℝ → ℝ) (r : ℝ) :
    layerVelocityTruncation n ε u r = ∑ j ∈ range (n + 1), ε ^ j * u j r := by
  rw [sum_range_succ', layerVelocityTruncation, pow_zero, one_mul, mul_sum]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [pow_succ']
  ring

private theorem layer_integrand_eq_sum (n : ℕ) (ε : ℝ) (u : ℕ → ℝ → ℝ) (d t : ℝ) :
    (1 + ε * d) * layerVelocityTruncation n ε u t / 2 =
      (∑ j ∈ range (n + 1), ε ^ j * ((u j t + d * layerShift (fun i ↦ u i t) j) / 2)) +
        ε ^ (n + 1) * (d * u n t / 2) := by
  induction n with
  | zero =>
    simp only [sum_range_succ, layerVelocityTruncation, Finset.range_zero, sum_empty,
      layerShift, mul_zero, zero_add, add_zero, pow_zero, pow_one, one_mul]
    ring
  | succ n ih =>
    have hv : layerVelocityTruncation (n + 1) ε u t =
        layerVelocityTruncation n ε u t + ε ^ (n + 1) * u (n + 1) t := by
      rw [layerVelocityTruncation_eq_sum, sum_range_succ, ← layerVelocityTruncation_eq_sum]
    rw [hv, sum_range_succ, layerShift, pow_succ' ε (n + 1)]
    linear_combination ih

/-- Exact integration adds only the coefficient of degree `n + 1` to the
normalized potential series through degree `n`. The hypotheses on `h` are
the radial recursion and its prescribed left-endpoint values. -/
theorem layerPotentialTruncation_eq_sum_add {n : ℕ} {ε a r : ℝ}
    {d₁ : ℝ → ℝ} {u h : ℕ → ℝ → ℝ}
    (hd : Continuous d₁) (hu : ∀ j ≤ n, Continuous (u j))
    (hh₀ : ∀ j ≤ n, h j a = 0)
    (hh : ∀ j ≤ n, ∀ t,
      HasDerivAt (h j) ((u j t + d₁ t * layerShift (fun i ↦ u i t) j) / 2) t) :
    layerPotentialTruncation n ε a d₁ u r =
      (∑ j ∈ range (n + 1), ε ^ j * h j r) +
        ε ^ (n + 1) * (∫ t in a..r, d₁ t * u n t / 2) := by
  let f := fun (j : ℕ) (t : ℝ) ↦ (u j t + d₁ t * layerShift (fun i ↦ u i t) j) / 2
  have hf (j : ℕ) (hj : j ≤ n) : Continuous (f j) := by
    have hs : Continuous (fun t ↦ layerShift (fun i ↦ u i t) j) := by
      cases j with
      | zero => exact continuous_const
      | succ j => exact hu j ((Nat.le_succ j).trans hj)
    exact ((hu j hj).add (hd.mul hs)).div_const _
  have hi : Continuous (fun t ↦ ∑ j ∈ range (n + 1), ε ^ j * f j t) :=
    continuous_finsetSum _ (fun j hj ↦ continuous_const.mul (hf j (Nat.le_of_lt_succ (mem_range.mp hj))))
  have he : Continuous (fun t ↦ ε ^ (n + 1) * (d₁ t * u n t / 2)) :=
    continuous_const.mul ((hd.mul (hu n le_rfl)).div_const _)
  unfold layerPotentialTruncation
  simp_rw [layer_integrand_eq_sum]
  change (∫ t in a..r, (∑ j ∈ range (n + 1), ε ^ j * f j t) +
      ε ^ (n + 1) * (d₁ t * u n t / 2)) = _
  rw [intervalIntegral.integral_add (hi.intervalIntegrable _ _) (he.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
  · congr 1
    apply sum_congr rfl
    intro j hj
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hh j hj' t)
        ((hf j hj').intervalIntegrable _ _), hh₀ j hj', sub_zero]
  · intro j hj
    exact (continuous_const.mul (hf j (Nat.le_of_lt_succ (mem_range.mp hj)))).intervalIntegrable _ _

/-- A finite polynomial residual whose first `k` coefficients vanish is
bounded by the sum of the surviving coefficient norms times `ε ^ k`.
For a Laurent residual this applies after multiplying by `ε`, so clearing
the singular transport costs one order when the result is divided by `ε`. -/
theorem norm_layer_residual_sum_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (k n : ℕ) (c : ℕ → V)
    (hc : ∀ j < k, c j = 0) :
    ‖∑ j ∈ range (k + n), ε ^ j • c j‖ ≤ ε ^ k * ∑ j ∈ range n, ‖c (k + j)‖ := by
  rw [sum_range_add, sum_eq_zero (fun j hj ↦ by rw [hc j (mem_range.mp hj), smul_zero]), zero_add,
    mul_sum]
  apply norm_sum_le_of_le
  intro j _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hε _), pow_add]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (pow_nonneg hε _)
    (pow_le_one₀ hε hε₁)) (norm_nonneg _)

/-- The radial derivative of the scaled potential obeys the same compact
trace power as the potential. This uses the exact radial primitive and the
pointwise coefficient bounds. -/
theorem abs_deriv_scaled_layer_potential_sub_le {n : ℕ} {ε a r Γ A D : ℝ}
    {u : ℕ → ℝ → ℝ} {d₁ : ℝ → ℝ}
    (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hΓ : 0 < Γ) (hu₀ : u 0 = layerRoot Γ)
    (hd : Continuous d₁) (hu : ∀ j ≤ n, Continuous (u j))
    (hb : ∀ j ≤ n, |u j r| ≤ A) (hdb : |d₁ r| ≤ D) :
    |deriv (fun t ↦ ε ^ 4 * (layerPotentialTruncation n ε a d₁ u t -
      layerPrimitive Γ t)) r| ≤ (((n : ℝ) + D * (1 + n)) * A / 2) * ε ^ 5 := by
  have ht := hasDerivAt_layerPotentialTruncation (n := n) (ε := ε) (a := a) (r := r) hd hu
  have hder :
      deriv (fun t ↦ ε ^ 4 * (layerPotentialTruncation n ε a d₁ u t -
        layerPrimitive Γ t)) r =
        ε ^ 4 * ((1 + ε * d₁ r) * layerVelocityTruncation n ε u r / 2 -
          layerRoot Γ r / 2) :=
    ((ht.sub (hasDerivAt_layer_primitive hΓ)).const_mul (ε ^ 4)).deriv
  rw [hder, abs_mul, abs_of_nonneg (pow_nonneg hε _), ← hu₀]
  exact (mul_le_mul_of_nonneg_left (abs_layer_integrand_sub_le hε hε₁ hdb hb)
    (pow_nonneg hε 4)).trans_eq (by ring)

/-- Dividing a finite polynomial residual by the expansion parameter loses
exactly one order in the estimate. -/
theorem norm_layer_laurent_residual_sum_le {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {ε : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (k n : ℕ) (c : ℕ → V)
    (hc : ∀ j < k + 1, c j = 0) :
    ‖ε⁻¹ • (∑ j ∈ range (k + 1 + n), ε ^ j • c j)‖ ≤
      ε ^ k * ∑ j ∈ range n, ‖c (k + 1 + j)‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
  apply (mul_le_mul_of_nonneg_left
    (norm_layer_residual_sum_le hε.le hε₁ (k + 1) n c hc) (inv_nonneg.mpr hε.le)).trans_eq
  rw [← mul_assoc, pow_succ', inv_mul_cancel_left₀ hε.ne']

/-- Taylor's remainder estimate for a regularized residual with vanishing
coefficients through degree `n`. This allows smooth coefficient functions
of the formal parameter and recovers the original residual by division. -/
theorem norm_layer_laurent_residual_taylor_le {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {ε b C : ℝ} {n : ℕ} {F : ℝ → V}
    (hε : 0 < ε) (hb : ε ≤ b) (hF : ContDiffOn ℝ (n + 1) F (Icc 0 b))
    (hzero : ∀ j ≤ n, iteratedDerivWithin j F (Icc 0 b) 0 = 0)
    (hC : ∀ t ∈ Icc 0 b, ‖iteratedDerivWithin (n + 1) F (Icc 0 b) t‖ ≤ C) :
    ‖ε⁻¹ • F ε‖ ≤ C * ε ^ n / (n.factorial : ℝ) := by
  have hp : taylorWithinEval F n (Icc 0 b) 0 ε = 0 := by
    rw [taylor_within_apply]
    exact sum_eq_zero fun j hj ↦ by rw [hzero j (Nat.le_of_lt_succ (mem_range.mp hj)), smul_zero]
  have h := taylor_mean_remainder_bound hF ⟨hε.le, hb⟩ hC
  rw [hp, sub_zero, sub_zero] at h
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
  apply (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hε.le)).trans_eq
  rw [← mul_div_assoc, pow_succ]
  congr 1
  field_simp

end NLW

module

public import NLW.Acoustic.PlateauLocalizedRadianRows
import NLW.Scalar.SmoothRamp

/-! # Radial boundary flux for plateau scale transport

A smooth exhaustion of the open radial region has vanishing boundary flux
when the weighted normal current is bounded by the distance to the edge
times an integrable function. This localizes a signed balance on the two
lifted sheets.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Carrier" r => weylPolynomialTestSet (r + 1) (Metric.closedBall (0 : Space) 1)

private def plateauScaleCutoff (a : ℝ) (j : ℕ) (r : ℝ) : ℝ :=
  Real.smoothTransition ((j : ℝ) * (r - a) - 1)

private theorem plateauScaleCutoff_tendsto (a r : ℝ) :
    Tendsto (fun j ↦ plateauScaleCutoff a j r) atTop
      (𝓝 (if a < r then (1 : ℝ) else 0)) := by
  by_cases hr : a < r
  · simp only [hr, ite_true]
    obtain ⟨N, hN⟩ := exists_nat_ge (2 / (r - a))
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with j hj
    have hjr := (div_le_iff₀ (sub_pos.mpr hr)).mp (hN.trans (Nat.cast_le.mpr hj))
    exact (Real.smoothTransition.one_of_one_le
      (show 1 ≤ (j : ℝ) * (r - a) - 1 by linarith only [hjr])).symm
  · simp only [hr, ite_false]
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun j ↦
      (Real.smoothTransition.zero_of_nonpos
        (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j)
          (sub_nonpos.mpr (le_of_not_gt hr))).trans zero_le_one))).symm

private theorem plateauScaleTransition_deriv_eq_zero {t : ℝ} (ht : t < 0 ∨ 1 < t) :
    deriv Real.smoothTransition t = 0 := by
  rcases ht with ht | ht
  · apply HasDerivAt.deriv
    apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ht] with y hy
    exact Real.smoothTransition.zero_of_nonpos hy.le
  · apply HasDerivAt.deriv
    apply (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with y hy
    exact Real.smoothTransition.one_of_one_le hy.le

/-- For step 3 of the proof of Proposition 8.1 (Section 8.10), the weighted normal current gives
vanishing cutoff flux if it decays linearly at the open radial edge. -/
theorem plateau_scale_cutoff_flux_tendsto_zero
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ρ w G : X → ℝ} {a : ℝ}
    (hρ : Measurable ρ) (hw : AEMeasurable w μ) (hG : Integrable G μ)
    (hcurrent : ∀ᵐ x ∂μ, a < ρ x → ‖w x‖ ≤ (ρ x - a) * ‖G x‖) :
    let flux (j : ℕ) (x : X) :=
      ((j : ℝ) * deriv Real.smoothTransition ((j : ℝ) * (ρ x - a) - 1)) * w x
    (∀ j, Integrable (flux j) μ) ∧
      Tendsto (fun j ↦ ∫ x, flux j x ∂μ) atTop (𝓝 0) := by
  intro flux
  obtain ⟨M, hM, hderiv⟩ := exists_abs_deriv_smoothTransition_le
  have hm (j : ℕ) : AEStronglyMeasurable (flux j) μ := by
    have harg : Measurable (fun x ↦ (j : ℝ) * (ρ x - a) - 1) :=
      (measurable_const.mul (hρ.sub measurable_const)).sub measurable_const
    have hd : Continuous (deriv Real.smoothTransition) :=
      (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
    exact (measurable_const.mul (hd.measurable.comp harg)).aestronglyMeasurable.mul
      hw.aestronglyMeasurable
  have hbound (j : ℕ) : ∀ᵐ x ∂μ, ‖flux j x‖ ≤ (2 * M) * ‖G x‖ := by
    filter_upwards [hcurrent] with x hx
    let t := (j : ℝ) * (ρ x - a) - 1
    change ‖((j : ℝ) * deriv Real.smoothTransition t) * w x‖ ≤ _
    by_cases ht : t < 0 ∨ 1 < t
    · rw [plateauScaleTransition_deriv_eq_zero ht, mul_zero, zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) hM) (norm_nonneg _)
    have ht₀ : 0 ≤ t := le_of_not_gt (fun h ↦ ht (Or.inl h))
    have ht₁ : t ≤ 1 := le_of_not_gt (fun h ↦ ht (Or.inr h))
    have hlow : 1 ≤ (j : ℝ) * (ρ x - a) := by linarith only [ht₀, t]
    have hhigh : (j : ℝ) * (ρ x - a) ≤ 2 := by linarith only [ht₁, t]
    have hr : a < ρ x := by
      by_contra! hr
      have hnonpos := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j) (sub_nonpos.mpr hr)
      linarith only [hlow, hnonpos]
    rw [norm_mul, norm_mul, Real.norm_eq_abs (j : ℝ), abs_of_nonneg (Nat.cast_nonneg j),
      Real.norm_eq_abs (deriv Real.smoothTransition t)]
    calc
      _ ≤ ((j : ℝ) * M) * ‖w x‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hderiv t) (Nat.cast_nonneg j)) (norm_nonneg _)
      _ ≤ ((j : ℝ) * M) * ((ρ x - a) * ‖G x‖) :=
        mul_le_mul_of_nonneg_left (hx hr) (mul_nonneg (Nat.cast_nonneg j) hM)
      _ = (((j : ℝ) * (ρ x - a)) * M) * ‖G x‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hhigh hM) (norm_nonneg _)
  have hI : Integrable (fun x ↦ (2 * M) * ‖G x‖) μ := hG.norm.const_mul _
  refine ⟨fun j ↦ hI.mono' (hm j) (hbound j), ?_⟩
  have hlim (x : X) : Tendsto (fun j ↦ flux j x) atTop (𝓝 (0 : ℝ)) := by
    apply tendsto_const_nhds.congr'
    by_cases hr : a < ρ x
    · obtain ⟨N, hN⟩ := exists_nat_ge (3 / (ρ x - a))
      filter_upwards [eventually_ge_atTop N] with j hj
      have hjr := (div_le_iff₀ (sub_pos.mpr hr)).mp (hN.trans (Nat.cast_le.mpr hj))
      have ht : 1 < (j : ℝ) * (ρ x - a) - 1 := by linarith only [hjr]
      change 0 = ((j : ℝ) * deriv Real.smoothTransition _) * w x
      rw [plateauScaleTransition_deriv_eq_zero (Or.inr ht), mul_zero, zero_mul]
    · refine Eventually.of_forall fun j ↦ ?_
      have hjr := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j)
        (sub_nonpos.mpr (le_of_not_gt hr))
      have ht : (j : ℝ) * (ρ x - a) - 1 < 0 := by linarith only [hjr]
      change 0 = ((j : ℝ) * deriv Real.smoothTransition _) * w x
      rw [plateauScaleTransition_deriv_eq_zero (Or.inl ht), mul_zero, zero_mul]
  simpa only [integral_zero] using
    (tendsto_integral_of_dominated_convergence (f := fun _ : X ↦ (0 : ℝ))
      (fun x ↦ (2 * M) * ‖G x‖) hm hI hbound (Eventually.of_forall hlim))

/-- For step 3 of the proof of Proposition 8.1 (Section 8.10), an integrable linear bound on each
weighted normal current localizes the summed balance to the open scale region on the original
carrier. -/
theorem plateau_scale_signed_balance_restrict_of_linear_current
    {outer a : ℝ} {p m : Measure ↥(Carrier outer)}
    {eP eM : ↥(Carrier outer) → Fin 12 → ℝ}
    (heP : Measurable eP) (heM : Measurable eM)
    (hrP : ∀ x, eP x 7 = x.val.2.2.2.2)
    (hrM : ∀ x, eM x 7 = x.val.2.2.2.2)
    {A : (Fin 12 → ℝ) → ℝ →ᵃ[ℝ] ((Fin 12 → ℝ) × ℝ)}
    {uP uM f : (Fin 12 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hbalance : ∀ g : (Fin 12 → ℝ) → ℝ, ContDiff ℝ ∞ g →
      (∫ x, fderiv ℝ g x (A x (uP x)).1 + (A x (uP x)).2 * g x ∂p.map eP) +
      (∫ x, fderiv ℝ g x (A x (uM x)).1 + (A x (uM x)).2 * g x ∂m.map eM) = 0)
    (hbulkP : Integrable (fun x ↦ fderiv ℝ f x (A x (uP x)).1 + (A x (uP x)).2 * f x)
      (p.map eP))
    (hbulkM : Integrable (fun x ↦ fderiv ℝ f x (A x (uM x)).1 + (A x (uM x)).2 * f x)
      (m.map eM))
    {GP GM : (Fin 12 → ℝ) → ℝ}
    (hGP : Integrable GP (p.map eP)) (hGM : Integrable GM (m.map eM))
    (hmP : AEMeasurable (fun x ↦ f x * (A x (uP x)).1 7) (p.map eP))
    (hmM : AEMeasurable (fun x ↦ f x * (A x (uM x)).1 7) (m.map eM))
    (hnP : ∀ᵐ x ∂p.map eP, a < x 7 → ‖f x * (A x (uP x)).1 7‖ ≤ (x 7 - a) * ‖GP x‖)
    (hnM : ∀ᵐ x ∂m.map eM, a < x 7 → ‖f x * (A x (uM x)).1 7‖ ≤ (x 7 - a) * ‖GM x‖) :
    let D : Set ↥(Carrier outer) := {x | a < x.val.2.2.2.2}
    (∫ x, fderiv ℝ f x (A x (uP x)).1 + (A x (uP x)).2 * f x ∂(p.restrict D).map eP) +
      (∫ x, fderiv ℝ f x (A x (uM x)).1 + (A x (uM x)).2 * f x ∂(m.restrict D).map eM) = 0 := by
  intro D
  let χ (j : ℕ) (x : Fin 12 → ℝ) := plateauScaleCutoff a j (x 7)
  let L : (Fin 12 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 7
  have hχ (j : ℕ) : ContDiff ℝ ∞ (χ j) :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul (L.contDiff.sub contDiff_const)).sub contDiff_const)
  have hder (j : ℕ) (x v : Fin 12 → ℝ) :
      f x * fderiv ℝ (χ j) x v =
        ((j : ℝ) * deriv Real.smoothTransition ((j : ℝ) * (x 7 - a) - 1)) *
          (f x * v 7) := by
    have harg := ((L.hasFDerivAt (x := x)).sub_const a |>.const_mul (j : ℝ)).sub_const 1
    have hs := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      ((j : ℝ) * (x 7 - a) - 1)).hasDerivAt
    have h := (hs.comp_hasFDerivAt x harg).fderiv
    change fderiv ℝ (χ j) x = _ at h
    rw [h]
    change f x * (deriv Real.smoothTransition ((j : ℝ) * (x 7 - a) - 1) *
      ((j : ℝ) * v 7)) = _
    ring
  have hread (e : ↥(Carrier outer) → Fin 12 → ℝ)
      (hr : ∀ x, e x 7 = x.val.2.2.2.2) (x : ↥(Carrier outer)) :
      Tendsto (fun j ↦ χ j (e x)) atTop (𝓝 (D.indicator (fun _ ↦ (1 : ℝ)) x)) := by
    have h := plateauScaleCutoff_tendsto a (e x 7)
    by_cases hx : x ∈ D
    · have hrad : a < e x 7 := by
        rw [hr x]
        exact hx
      simpa only [hrad, ite_true, indicator_of_mem hx, χ] using h
    · have hrad : ¬ a < e x 7 := by
        rw [hr x]
        exact hx
      simpa only [hrad, ite_false, indicator_of_notMem hx, χ] using h
  have hradius : Measurable (fun x : ↥(Carrier outer) ↦ x.val.2.2.2.2) := by
    have heq : (fun x : ↥(Carrier outer) ↦ x.val.2.2.2.2) = L ∘ eP :=
      funext fun x ↦ (hrP x).symm
    rw [heq]
    exact L.continuous.measurable.comp heP
  have hD : MeasurableSet D := measurableSet_lt measurable_const hradius
  have hcoord : Measurable (fun x : Fin 12 → ℝ ↦ x 7) := L.continuous.measurable
  obtain ⟨hIP, hlimP⟩ := plateau_scale_cutoff_flux_tendsto_zero
    (ρ := fun x : Fin 12 → ℝ ↦ x 7) hcoord hmP hGP hnP
  obtain ⟨hIM, hlimM⟩ := plateau_scale_cutoff_flux_tendsto_zero
    (ρ := fun x : Fin 12 → ℝ ↦ x 7) hcoord hmM hGM hnM
  refine integral_graph_join_pair_localized_of_cutoff_flux hD heP heM hf hχ hbalance
    (fun j x ↦ ?_) (.of_forall (hread eP hrP)) (.of_forall (hread eM hrM))
    hbulkP hbulkM (fun j ↦ ?_) (fun j ↦ ?_) ?_
  · change ‖Real.smoothTransition ((j : ℝ) * (x 7 - a) - 1)‖ ≤ 1
    rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · simpa only [hder] using hIP j
  · simpa only [hder] using hIM j
  · simpa only [hder, add_zero] using hlimP.add hlimM

end NLW

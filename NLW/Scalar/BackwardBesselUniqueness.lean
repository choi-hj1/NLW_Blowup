module

public import NLW.Scalar.BackwardBesselEnergyData
public import NLW.Scalar.BackwardBesselRemainder

import Mathlib.Tactic.NormNum

/-! # Zero-past uniqueness for the order-minus-three weak adjoint

The order-minus-seven Bessel conjugation puts the energy in the order-one
and order-zero charts. Local ellipticity and the spatial form estimates give
zero energy on each closed interval starting at the zero-past time.
-/

public section

open Filter MeasureTheory Set FourierTransform
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "S" => 𝓢(Space, ℂ)
local notation "realInner" => (@Inner.inner ℝ L² (Inner.rclikeToReal ℂ L²))

private theorem real_constant_of_real_coefficient (c : ℂ) (f : S)
    (hf : ∀ x, (backwardBesselPhysicalCoefficient c f x).im = 0) :
    (c.re : ℂ) = c := by
  have hlim : Tendsto (backwardBesselPhysicalCoefficient c f) (cocompact Space) (𝓝 c) := by
    change Tendsto (fun x : Space ↦ c + (𝓕⁻ f : S) x) (cocompact Space) (𝓝 c)
    simpa only [add_zero] using
      (tendsto_const_nhds (x := c)).add (SchwartzMap.tendsto_cocompact (𝓕⁻ f : S))
  have him := Complex.continuous_im.continuousAt.tendsto.comp hlim
  have heq : Complex.im ∘ backwardBesselPhysicalCoefficient c f = fun _ : Space ↦ (0 : ℝ) :=
    funext hf
  rw [heq] at him
  have hzero : c.im = 0 := tendsto_nhds_unique him tendsto_const_nhds
  exact Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans hzero.symm)

/-- The concrete order-minus-three weak adjoint has no nonzero locally integrable
solution with zero past. Ellipticity is required uniformly on each compact
forward time interval, with a constant allowed to depend on the interval. -/
theorem ae_eq_zero_of_backward_bessel_weak_adjoint
    (b : ℝ) (β : Fin 3 → BackwardBesselCoefficientFamily)
    (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)
    (G : ℝ → Space → Fin 3 → Fin 3 → ℝ)
    (hβ : ∀ t i x, (backwardBesselPhysicalCoefficient ((β i).constant t) ((β i).profile t) x).im = 0)
    (hG : ∀ t x i j, (G t x i j : ℂ) =
      backwardBesselPhysicalCoefficient ((g i j).constant t) ((g i j).profile t) x)
    (hsymm : ∀ t x i j, G t x i j = G t x j i)
    {a : ℝ} {z : ℝ → L²} (hz : LocallyIntegrable z)
    (hell : ∀ r ≥ a, ∃ ell > 0, ∀ t ∈ Icc a r, ∀ x (η : Fin 3 → ℝ),
      ell * (∑ i, η i ^ 2) ≤ ∑ i, ∑ j, G t x i j * (η i * η j))
    (hpast : ∀ᵐ t ∂volume, t < a → z t = 0)
    (hsecond : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ t, deriv (deriv φ) t • backwardBesselLower 2 (z t)) +
        (∫ t, deriv φ t • backwardBesselWeakAdjointB (-3) b β t (z t)) =
      ∫ t, φ t • backwardBesselAdjointC (-3) b β g t (z t)) :
    z =ᵐ[volume] (fun _ ↦ 0) := by
  let _ : InnerProductSpace ℝ L² := InnerProductSpace.rclikeToReal ℂ L²
  obtain ⟨Z, Y, hrep, hZ, hY, hw, hsys, hzero⟩ :=
    exists_backwardBesselEnergy_system b β g hz hpast hsecond
  have hre (t : ℝ) (i j : Fin 3) :
      (((g i j).constant t).re : ℂ) = (g i j).constant t :=
    real_constant_of_real_coefficient _ _ fun x ↦
      (congrArg Complex.im (hG t x i j).symm).trans (Complex.ofReal_im _)
  have hGr (t : ℝ) (x : Space) (i j : Fin 3) :
      (G t x i j : ℂ) =
        backwardBesselPhysicalCoefficient (((g i j).constant t).re : ℂ) ((g i j).profile t) x := by
    rw [hre]
    exact hG t x i j
  let I : L² →L[ℝ] L² := (backwardBesselLower 1).restrictScalars ℝ
  let u (t : ℝ) := I (Z t)
  let w := backwardBesselEnergyVelocityLift b β Z Y
  let v (t : ℝ) := I (w t)
  let T (t : ℝ) : L² →ₗ[ℝ] L² :=
    ((backwardBesselDrift 1 (fun i ↦ (β i).constant t)
      (fun i ↦ (β i).profile t)).restrictScalars ℝ).toLinearMap
  let Tu (t : ℝ) := backwardBesselDrift 2 (fun i ↦ (β i).constant t)
    (fun i ↦ (β i).profile t) (Z t)
  let m (t : ℝ) := backwardBesselDivergence 2 (fun i j ↦ (g i j).constant t)
    (fun i j ↦ (g i j).profile t) (Z t)
  let A := backwardBesselEnergyForm g
  let d (t : ℝ) := backwardBesselEnergyFormDeriv g t (u t) (u t)
  have hZ_forward (r : ℝ) (hr : a ≤ r) : Z r = 0 := by
    obtain ⟨ell, hell_pos, hell_on⟩ := hell r hr
    obtain ⟨Λ, _, hΛ⟩ := backwardBesselEnergyForm_uniform_bound g
      (isCompact_Icc : IsCompact (Icc a r))
    obtain ⟨L, hL, hLbound⟩ := backwardBesselEnergyFormDeriv_uniform_bound g
      (isCompact_Icc : IsCompact (Icc a r))
    obtain ⟨K, hK, hKbound⟩ := backwardBesselEnergyForm_transport_uniform_bound β g
      (isCompact_Icc : IsCompact (Icc a r)) (fun t _ ↦ hβ t) (fun t _ ↦ hGr t)
      (fun t _ ↦ hsymm t)
    obtain ⟨R, hR, hRbound⟩ := exists_backwardBesselEnergy_remainder_bound_on_Icc b β g hr
    let q := min 1 (ell * (2 * Real.pi) ^ 2)
    have hq : 0 < q := lt_min zero_lt_one (mul_pos hell_pos (by positivity))
    let c := Real.sqrt q⁻¹
    have hc : 0 ≤ c := Real.sqrt_nonneg _
    have hc_sq : c ^ 2 = q⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hq.le)
    have hnonneg (t : ℝ) (ht : t ∈ Icc a r) : 0 ≤ A t (u t) (u t) := by
      rw [backwardBesselEnergyForm_apply]
      exact backwardBesselForm_nonneg (hGr t) (fun x η ↦
        (mul_nonneg hell_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
          (hell_on t ht x η)) (u t)
    have hEll (t : ℝ) (ht : t ∈ Icc a r) :
        ‖u t‖ ^ 2 ≤ c ^ 2 * (‖I (u t)‖ ^ 2 + A t (u t) (u t)) := by
      have h := backwardBesselForm_coercive (hGr t) (hell_on t ht) (u t)
      rw [hc_sq, backwardBesselEnergyForm_apply]
      calc
        ‖u t‖ ^ 2 = q⁻¹ * (q * ‖u t‖ ^ 2) := by
          rw [← mul_assoc, inv_mul_cancel₀ hq.ne', one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hq.le)
    have hsym (t : ℝ) (x y : L²) : A t x y = A t y x := by
      simp only [A, backwardBesselEnergyForm_apply]
      exact backwardBesselForm_symm (hGr t) (hsymm t) x y
    have hskew (t : ℝ) (x y : L²) : realInner (I x) (T t y) + realInner (T t x) (I y) = 0 :=
      backwardBesselDrift_order_one_skew _ _ (hβ t) x y
    have hpair (t : ℝ) (y : L²) : realInner (I y) (m t) = A t (u t) y := by
      have hm : m t = backwardBesselDivergence 2 (fun i j ↦ (((g i j).constant t).re : ℂ))
          (fun i j ↦ (g i j).profile t) (Z t) := by
        simp only [m, hre]
      rw [hm, backwardBesselEnergyForm_apply]
      exact backwardBesselDivergence_order_two_pair (hGr t) (hsymm t) (Z t) y
    have hinit := backwardBesselEnergy_zero b β (hzero a le_rfl).1 (hzero a le_rfl).2
    have hvanish := waveForm_eq_zero_on_of_zero_initial
      (i := I) (A := A) (T := T) (u := u) (v := v) (w := w) (Tu := Tu) (m := m)
      (d := d) (a := a) (b := r) (c := c) (Λ := Λ) (L := L) (K := K) (R := R)
      (r := backwardBesselEnergyDisplacementRemainder b β Z)
      (g := backwardBesselEnergyVelocityRemainder b β g Z Y)
      hc hL hK hR (continuous_backwardBesselEnergyForm g).continuousOn
      (I.continuous.comp hZ).continuousOn (I.continuous.comp hw).continuousOn
      hnonneg hEll (fun t ht ↦ hΛ t (Ioo_subset_Icc_self ht))
      (fun t _ ↦ hasDerivAt_backwardBesselEnergyForm_apply g t (u t) (u t))
      (fun t ht ↦ hLbound t (Ioo_subset_Icc_self ht) (u t))
      (fun t ht ↦ hKbound t (Ioo_subset_Icc_self ht) (Z t))
      (fun t _ ↦ hsym t) (fun t _ ↦ hskew t)
      (fun _ _ ↦ rfl)
      (fun t _ ↦ backwardBesselEnergy_drift_lift β t (Z t)) (fun t _ ↦ hpair t)
      (fun t ht ↦ (hRbound t (Ioo_subset_Icc_self ht) Z Y).1)
      (fun t ht ↦ (hRbound t (Ioo_subset_Icc_self ht) Z Y).2)
      (fun t _ ↦ (hsys t).1) (fun t _ ↦ (hsys t).2) hinit.1 hinit.2.2
    apply backwardBesselLower_injective 1
    exact (hvanish r (right_mem_Icc.mpr hr)).1.trans (map_zero _).symm
  filter_upwards [hrep] with t ht
  have hzt : Z t = 0 := by
    by_cases h : a ≤ t
    · exact hZ_forward t h
    · exact (hzero t (le_of_not_ge h)).1
  apply backwardBesselLower_injective 2
  exact ht.symm.trans (hzt.trans (map_zero _).symm)

end NLW

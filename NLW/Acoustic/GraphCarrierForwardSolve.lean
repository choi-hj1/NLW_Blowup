module

public import NLW.Acoustic.FinitePhysicalReversedAgreement
import all NLW.Acoustic.ShiftedWordLimitAssembly

/-! # Forced energy inequality for the linear symmetric hyperbolic system

Lemma B.4, for Theorem 3(ii). For the project's linear symmetric hyperbolic system `A ∂ₜw + ∑ⱼ Sⱼ
∂ⱼw = L w + f` on the section space (the framework of `ShiftedHyperbolicCoefficients` /
`IsShiftedHyperbolicSolution`), the energy `E = ⟪w, A w⟫` satisfies `E' ≤ 2κE + 2√E g` with `κ = (K
+ 5B + 2L₀) / (2c)` depending only on the uniform coefficient bounds and `g = ‖f‖ / √c`. For forward
solutions from zero data this gives the exponentially weighted estimate `(μ - κ)² ∫ e^{-2μt} E ≤ ∫
e^{-2μt} g²`, uniform in the length of the time interval.
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped Topology

local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter

noncomputable section

private theorem hasDerivAt_exp_weight' (μ t : ℝ) :
    HasDerivAt (fun x ↦ Real.exp (-(2 * μ) * x)) (-(2 * μ) * Real.exp (-(2 * μ) * t)) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -(2 * μ) * x) (-(2 * μ)) t := by
    simpa using (hasDerivAt_id t).const_mul (-(2 * μ))
  exact h1.exp.congr_deriv (mul_comm _ _)

/-- Weighted Grönwall inequality on a closed time interval, with the energy
only continuous on the interval and differentiable inside. -/
theorem two_mul_sub_mul_integral_exp_weight_le_of_continuousOn
    {E E' G : ℝ → ℝ} {a T κ μ : ℝ} (haT : a ≤ T)
    (hEc : ContinuousOn E (Icc a T)) (hE : ∀ t ∈ Ioo a T, HasDerivAt E (E' t) t)
    (hG : ContinuousOn G (Icc a T))
    (ha : E a = 0) (hT : 0 ≤ E T)
    (hineq : ∀ t ∈ Ioo a T, E' t ≤ 2 * κ * E t + G t) :
    2 * (μ - κ) * ∫ t in a..T, Real.exp (-(2 * μ) * t) * E t ≤
      ∫ t in a..T, Real.exp (-(2 * μ) * t) * G t := by
  let w : ℝ → ℝ := fun t ↦ Real.exp (-(2 * μ) * t)
  have hwc : Continuous w := by fun_prop
  let k : ℝ → ℝ := fun s ↦ 2 * (μ - κ) * (w s * E s) - w s * G s
  have hk : ContinuousOn k (Icc a T) :=
    (continuousOn_const.mul (hwc.continuousOn.mul hEc)).sub (hwc.continuousOn.mul hG)
  have hsub (t : ℝ) (ht : t ∈ Icc a T) : uIcc a t ⊆ Icc a T := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  let Φ : ℝ → ℝ := fun t ↦ w t * E t + ∫ s in a..t, k s
  have hΦ (t : ℝ) (ht : t ∈ Ioo a T) :
      HasDerivAt Φ (w t * (E' t - 2 * κ * E t - G t)) t := by
    have hprim : HasDerivAt (fun x ↦ ∫ s in a..x, k s) (k t) t :=
      intervalIntegral.integral_hasDerivAt_right
        ((hk.mono (hsub t (Ioo_subset_Icc_self ht))).intervalIntegrable)
        ((hk.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
        (hk.continuousAt (Icc_mem_nhds ht.1 ht.2))
    have h := ((hasDerivAt_exp_weight' μ t).mul (hE t ht)).add hprim
    exact h.congr_deriv (by simp only [k, w]; ring)
  have hΦc : ContinuousOn Φ (Icc a T) := by
    have hp : ContinuousOn (fun x ↦ ∫ s in a..x, k s) (uIcc a T) :=
      intervalIntegral.continuousOn_primitive_interval
        (by rw [uIcc_of_le haT]; exact hk.integrableOn_Icc)
    rw [uIcc_of_le haT] at hp
    exact (hwc.continuousOn.mul hEc).add hp
  have hanti : AntitoneOn Φ (Icc a T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a T) hΦc
      (f' := fun t ↦ w t * (E' t - 2 * κ * E t - G t))
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht ⊢
      exact (hΦ t ht).hasDerivWithinAt
    · rw [interior_Icc] at ht
      have h := hineq t ht
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hle := hanti ⟨le_rfl, haT⟩ ⟨haT, le_rfl⟩ haT
  have hΦa : Φ a = 0 := by
    simp only [Φ, ha, mul_zero, intervalIntegral.integral_same, add_zero]
  have hint : (∫ s in a..T, k s) = 2 * (μ - κ) * (∫ t in a..T, w t * E t) -
      ∫ t in a..T, w t * G t := by
    simp only [k]
    have h1 : ContinuousOn (fun s ↦ 2 * (μ - κ) * (w s * E s)) (uIcc a T) := by
      rw [uIcc_of_le haT]; exact continuousOn_const.mul (hwc.continuousOn.mul hEc)
    have h2 : ContinuousOn (fun s ↦ w s * G s) (uIcc a T) := by
      rw [uIcc_of_le haT]; exact hwc.continuousOn.mul hG
    rw [intervalIntegral.integral_sub h1.intervalIntegrable h2.intervalIntegrable,
      intervalIntegral.integral_const_mul]
  have hwT : 0 ≤ w T * E T := mul_nonneg (Real.exp_pos _).le hT
  have hΦT : Φ T = w T * E T + ∫ s in a..T, k s := rfl
  rw [hΦa, hΦT, hint] at hle
  change 2 * (μ - κ) * (∫ t in a..T, w t * E t) ≤ ∫ t in a..T, w t * G t
  linarith

/-- An energy estimate with an exponential weight on a closed interval, for Theorem 3(ii): a forward
energy from zero data with `E' ≤ 2κE + 2√E g` obeys `(μ - κ)² ∫ e^{-2μt} E ≤ ∫ e^{-2μt} g²` for
every `μ > κ`. -/
theorem sq_sub_mul_integral_exp_weight_le_of_continuousOn
    {E E' g : ℝ → ℝ} {a T κ μ : ℝ} (hκμ : κ < μ) (haT : a ≤ T)
    (hEc : ContinuousOn E (Icc a T)) (hE : ∀ t ∈ Ioo a T, HasDerivAt E (E' t) t)
    (hg : ContinuousOn g (Icc a T))
    (ha : E a = 0) (hnn : ∀ t ∈ Icc a T, 0 ≤ E t)
    (hineq : ∀ t ∈ Ioo a T, E' t ≤ 2 * κ * E t + 2 * Real.sqrt (E t) * g t) :
    (μ - κ) ^ 2 * ∫ t in a..T, Real.exp (-(2 * μ) * t) * E t ≤
      ∫ t in a..T, Real.exp (-(2 * μ) * t) * g t ^ 2 := by
  set ε := μ - κ with hε_def
  have hε : 0 < ε := sub_pos.2 hκμ
  have hG : ContinuousOn (fun t ↦ g t ^ 2 / ε) (Icc a T) := (hg.pow 2).div_const ε
  have hpt (t : ℝ) (ht : t ∈ Ioo a T) :
      E' t ≤ 2 * ((μ + κ) / 2) * E t + g t ^ 2 / ε := by
    have h := hineq t ht
    set s := Real.sqrt (E t)
    have hs : s ^ 2 = E t := Real.sq_sqrt (hnn t (Ioo_subset_Icc_self ht))
    have key : ε * s ^ 2 + g t ^ 2 / ε - 2 * s * g t = (ε * s - g t) ^ 2 / ε := by
      field_simp
      ring
    have hnonneg : 0 ≤ (ε * s - g t) ^ 2 / ε := div_nonneg (sq_nonneg _) hε.le
    have h2 : 2 * ((μ + κ) / 2) * E t = 2 * κ * E t + ε * s ^ 2 := by
      rw [hs, hε_def]; ring
    rw [h2]
    linarith
  have hmain := two_mul_sub_mul_integral_exp_weight_le_of_continuousOn (μ := μ) haT hEc hE hG ha
    (hnn T ⟨haT, le_rfl⟩) hpt
  have hc : 2 * (μ - (μ + κ) / 2) = ε := by rw [hε_def]; ring
  rw [hc] at hmain
  have hr : (∫ t in a..T, Real.exp (-(2 * μ) * t) * (g t ^ 2 / ε)) =
      ε⁻¹ * ∫ t in a..T, Real.exp (-(2 * μ) * t) * g t ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext t
    rw [div_eq_mul_inv]
    ring
  rw [hr] at hmain
  have h3 := mul_le_mul_of_nonneg_left hmain hε.le
  rw [← mul_assoc ε ε⁻¹, mul_inv_cancel₀ hε.ne', one_mul, ← mul_assoc, ← sq] at h3
  exact h3

/-- Energy identity for the linear symmetric hyperbolic system: the energy
`⟪w, A w⟫` is differentiable inside the interval, the flux terms being
converted into coefficient derivatives by skew-adjointness of the tangential
derivatives. -/
theorem IsShiftedHyperbolicSolution.hasDerivAt_energy {J a b c K B L₀ : ℝ}
    {A A' : ℝ → H →L[ℝ] H} {S S' : Letter → ℝ → H →L[ℝ] H} {L : ℝ → H →L[ℝ] H}
    {f w v : ℝ → H} {d : Letter → ℝ → H}
    (hC : ShiftedHyperbolicCoefficients J a b c K B L₀ A A' S S' L)
    (h : IsShiftedHyperbolicSolution J a b A S L f w v d) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s ↦ inner ℝ (w s) (A s (w s)))
      (inner ℝ (w t) (A' t (w t)) + ∑ j, inner ℝ (w t) (S' j t (w t)) +
        2 * inner ℝ (w t) (L t (w t) + f t)) t := by
  have hio : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have hwd : HasDerivAt w (v t) t :=
    (h.hasDerivWithinAt t hio).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hcancel (j : Letter) : 2 * inner ℝ (w t) (S j t (d j t)) =
      -inner ℝ (w t) (S' j t (w t)) := by
    have hh := (h.tangential t hio j).inner_eq_neg
      (shifted_coeff_mul_deriv (hC.flux_deriv t hio j) (h.tangential t hio j))
    have hsymm : inner ℝ (d j t) (S j t (w t)) = inner ℝ (w t) (S j t (d j t)) :=
      ((hC.flux_symm t hio j).apply_clm _ _).symm.trans (real_inner_comm _ _)
    rw [hsymm, inner_add_right] at hh
    linarith
  have hpair := congrArg (fun z : H => inner ℝ (w t) z) (h.equation t hio)
  simp only [inner_add_right, inner_sum] at hpair
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset Letter)) rfl
    (fun j _ => hcancel j)
  rw [← Finset.mul_sum, Finset.sum_neg_distrib] at hsum
  have henergy := hasDerivWithinAt_symmetric_energy hwd.hasDerivWithinAt
    (s := Set.univ) (hC.hasDerivAt t ht).hasDerivWithinAt (hC.symm t hio)
  apply hasDerivWithinAt_univ.mp
  convert henergy using 1
  rw [real_inner_comm (A t (w t)) (v t), (hC.symm t hio).apply_clm (w t) (v t)]
  simp only [inner_add_right]
  linarith

/-- The forced energy inequality `E' ≤ 2κE + 2√E g` for symmetric systems (Lemma B.4) with `κ = (K +
5B + 2L₀) / (2c)` and `g = ‖f‖ / √c`. -/
theorem ShiftedHyperbolicCoefficients.energy_deriv_le {J a b c K B L₀ : ℝ}
    {A A' : ℝ → H →L[ℝ] H} {S S' : Letter → ℝ → H →L[ℝ] H} {L : ℝ → H →L[ℝ] H}
    (hc : 0 < c) (hK : 0 ≤ K) (hB : 0 ≤ B) (hL₀ : 0 ≤ L₀)
    (hC : ShiftedHyperbolicCoefficients J a b c K B L₀ A A' S S' L)
    {t : ℝ} (ht : t ∈ Ioo a b) (z F : H) :
    inner ℝ z (A' t z) + ∑ j, inner ℝ z (S' j t z) + 2 * inner ℝ z (L t z + F) ≤
      2 * ((K + 5 * B + 2 * L₀) / (2 * c)) * inner ℝ z (A t z) +
        2 * Real.sqrt (inner ℝ z (A t z)) * (‖F‖ / Real.sqrt c) := by
  have hio : t ∈ Icc a b := Ioo_subset_Icc_self ht
  set e := inner ℝ z (A t z)
  have hcoef (G : H →L[ℝ] H) (N : ℝ) (hN : ‖G‖ ≤ N) :
      inner ℝ z (G z) ≤ N * ‖z‖ ^ 2 :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (G.le_of_opNorm_le hN _) (norm_nonneg _)).trans_eq (by ring)))
  have hdiv : ∑ j, inner ℝ z (S' j t z) ≤ 5 * B * ‖z‖ ^ 2 := by
    calc
      _ ≤ ∑ _ : Letter, B * ‖z‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => hcoef _ _ (hC.flux_deriv_bound t ht j)
      _ = _ := by simp [mul_assoc]
  have hA' := hcoef _ _ (hC.deriv_bound t ht)
  have hLz := hcoef _ _ (hC.lower_bound t hio)
  have hfz : inner ℝ z F ≤ ‖z‖ * ‖F‖ := real_inner_le_norm _ _
  have hcz : c * ‖z‖ ^ 2 ≤ e := hC.coercive t hio z
  have hsq : Real.sqrt c * ‖z‖ ≤ Real.sqrt e := by
    have := Real.sqrt_le_sqrt hcz
    rwa [Real.sqrt_mul hc.le, Real.sqrt_sq (norm_nonneg _)] at this
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hκ : 2 * ((K + 5 * B + 2 * L₀) / (2 * c)) * c = K + 5 * B + 2 * L₀ := by
    field_simp
  have h1 : (K + 5 * B + 2 * L₀) * ‖z‖ ^ 2 ≤ 2 * ((K + 5 * B + 2 * L₀) / (2 * c)) * e := by
    have hm := mul_le_mul_of_nonneg_left hcz
      (show 0 ≤ 2 * ((K + 5 * B + 2 * L₀) / (2 * c)) by positivity)
    calc (K + 5 * B + 2 * L₀) * ‖z‖ ^ 2 =
          2 * ((K + 5 * B + 2 * L₀) / (2 * c)) * (c * ‖z‖ ^ 2) := by
          linear_combination (-‖z‖ ^ 2) * hκ
      _ ≤ _ := hm
  have h2 : ‖z‖ * ‖F‖ ≤ Real.sqrt e * (‖F‖ / Real.sqrt c) := by
    rw [mul_div_assoc', le_div_iff₀ hsc]
    calc ‖z‖ * ‖F‖ * Real.sqrt c = (Real.sqrt c * ‖z‖) * ‖F‖ := by ring
      _ ≤ Real.sqrt e * ‖F‖ := mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
  rw [inner_add_right]
  linarith

/-- **Energy estimate with an exponential weight, for Theorem 3(ii).** A forward solution of the
linear symmetric hyperbolic system from zero data on `[a, b]` with continuous source `f` satisfies,
for every `μ > κ = (K + 5B + 2L₀) / (2c)`, `(μ - κ)² ∫ₐᵇ e^{-2μt} ⟪w, A w⟫ ≤ ∫ₐᵇ e^{-2μt} (‖f‖ /
√c)²`. The constant depends only on the uniform coefficient bounds, not on the length of the
interval. -/
theorem IsShiftedHyperbolicSolution.sq_sub_mul_integral_exp_weight_energy_le
    {J a b c K B L₀ μ : ℝ}
    {A A' : ℝ → H →L[ℝ] H} {S S' : Letter → ℝ → H →L[ℝ] H} {L : ℝ → H →L[ℝ] H}
    {f w v : ℝ → H} {d : Letter → ℝ → H} (hab : a ≤ b)
    (hc : 0 < c) (hK : 0 ≤ K) (hB : 0 ≤ B) (hL₀ : 0 ≤ L₀)
    (hC : ShiftedHyperbolicCoefficients J a b c K B L₀ A A' S S' L)
    (h : IsShiftedHyperbolicSolution J a b A S L f w v d)
    (hf : ContinuousOn f (Icc a b)) (h0 : w a = 0)
    (hμ : (K + 5 * B + 2 * L₀) / (2 * c) < μ) :
    (μ - (K + 5 * B + 2 * L₀) / (2 * c)) ^ 2 *
        ∫ t in a..b, Real.exp (-(2 * μ) * t) * inner ℝ (w t) (A t (w t)) ≤
      ∫ t in a..b, Real.exp (-(2 * μ) * t) * (‖f t‖ / Real.sqrt c) ^ 2 := by
  have hwc : ContinuousOn w (Icc a b) := fun t ht ↦ (h.hasDerivWithinAt t ht).continuousWithinAt
  have hEc : ContinuousOn (fun s ↦ inner ℝ (w s) (A s (w s))) (Icc a b) :=
    hwc.inner (hC.continuousOn.clm_apply hwc)
  have hnn (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ inner ℝ (w t) (A t (w t)) :=
    (mul_nonneg hc.le (sq_nonneg _)).trans (hC.coercive t ht (w t))
  exact sq_sub_mul_integral_exp_weight_le_of_continuousOn hμ hab hEc
    (fun t ht ↦ h.hasDerivAt_energy hC ht) (hf.norm.div_const _) (by simp [h0]) hnn
    (fun t ht ↦ hC.energy_deriv_le hc hK hB hL₀ ht (w t) (f t))

/-- The `H⁰` form of the time-line estimate: with the coercivity of `A`, `(μ - κ)² ∫ e^{-2μt} c‖w‖²
≤ ∫ e^{-2μt} ‖f‖² / c` for forward solutions from zero data (Section 6.5, Theorem 3(ii)).
-/
theorem IsShiftedHyperbolicSolution.sq_sub_mul_integral_exp_weight_norm_le
    {J a b c K B L₀ μ : ℝ}
    {A A' : ℝ → H →L[ℝ] H} {S S' : Letter → ℝ → H →L[ℝ] H} {L : ℝ → H →L[ℝ] H}
    {f w v : ℝ → H} {d : Letter → ℝ → H} (hab : a ≤ b)
    (hc : 0 < c) (hK : 0 ≤ K) (hB : 0 ≤ B) (hL₀ : 0 ≤ L₀)
    (hC : ShiftedHyperbolicCoefficients J a b c K B L₀ A A' S S' L)
    (h : IsShiftedHyperbolicSolution J a b A S L f w v d)
    (hf : ContinuousOn f (Icc a b)) (h0 : w a = 0)
    (hμ : (K + 5 * B + 2 * L₀) / (2 * c) < μ) :
    (μ - (K + 5 * B + 2 * L₀) / (2 * c)) ^ 2 *
        ∫ t in a..b, Real.exp (-(2 * μ) * t) * (c * ‖w t‖ ^ 2) ≤
      ∫ t in a..b, Real.exp (-(2 * μ) * t) * (‖f t‖ / Real.sqrt c) ^ 2 := by
  have hwc : ContinuousOn w (Icc a b) := fun t ht ↦ (h.hasDerivWithinAt t ht).continuousWithinAt
  have hEc : ContinuousOn (fun s ↦ inner ℝ (w s) (A s (w s))) (Icc a b) :=
    hwc.inner (hC.continuousOn.clm_apply hwc)
  have hexp : Continuous (fun t : ℝ ↦ Real.exp (-(2 * μ) * t)) := by fun_prop
  have hmono : (∫ t in a..b, Real.exp (-(2 * μ) * t) * (c * ‖w t‖ ^ 2)) ≤
      ∫ t in a..b, Real.exp (-(2 * μ) * t) * inner ℝ (w t) (A t (w t)) := by
    refine intervalIntegral.integral_mono_on hab ?_ ?_ fun t ht ↦ ?_
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hab]
      exact hexp.continuousOn.mul (continuousOn_const.mul (hwc.norm.pow 2))
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hab]
      exact hexp.continuousOn.mul hEc
    · exact mul_le_mul_of_nonneg_left (hC.coercive t ht (w t)) (Real.exp_pos _).le
  exact (mul_le_mul_of_nonneg_left hmono (sq_nonneg _)).trans
    (h.sq_sub_mul_integral_exp_weight_energy_le hab hc hK hB hL₀ hC hf h0 hμ)

end

end NLW

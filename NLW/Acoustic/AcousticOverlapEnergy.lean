module

public import NLW.Acoustic.FiniteGraphSymmetrizer
public import NLW.Angular.SymmetricEnergy
public import NLW.Angular.SymmetricMatrixKernel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Initial-section energy on the exact acoustic overlap

A normal evolution controls its terminal tangential energy from the Lebesgue
integrals of the fields and forcing over the preceding overlap.
-/

public section

open MeasureTheory Set
open scoped BigOperators

namespace NLW

/-- Integrate a one-sided differential inequality against the backward exponential
factor. The forcing only needs to be integrable in the evolution variable. -/
theorem le_exp_mul_add_integral_of_hasDerivWithinAt
    {e rate f : ℝ → ℝ} {a b K : ℝ}
    (hab : a ≤ b) (hK : 0 ≤ K) (he : ContinuousOn e (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivWithinAt e (rate t) (Ioi t) t)
    (hrate : ∀ t ∈ Ioo a b, rate t ≤ K * e t + f t)
    (hint : IntegrableOn f (Icc a b))
    (hf : ∀ t ∈ Icc a b, 0 ≤ f t) :
    e b ≤ Real.exp (K * (b - a)) * (e a + ∫ t in a..b, f t) := by
  let weight (t : ℝ) := Real.exp (K * (b - t))
  have hw : Continuous weight :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hwle (t : ℝ) (ht : t ∈ Icc a b) : weight t ≤ weight a :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_left ht.1 b) hK)
  have hmajor : IntegrableOn (fun t => weight t * f t) (Icc a b) := by
    refine (hint.const_mul (weight a)).mono' (hw.aestronglyMeasurable.mul hint.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hf t ht))]
    exact mul_le_mul_of_nonneg_right (hwle t ht) (hf t ht)
  have hprod (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivWithinAt (fun s => weight s * e s)
        (weight t * (rate t - K * e t)) (Ioi t) t := by
    have hw' := (((hasDerivAt_const t b).sub (hasDerivAt_id t)).const_mul K).exp
    have hmul := hw'.hasDerivWithinAt.mul (hd t ht)
    convert hmul using 1
    · rfl
    · change weight t * (rate t - K * e t) = weight t * (K * (0 - 1)) * e t + weight t * rate t
      ring
  have hstep := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab
    (hw.continuousOn.mul he) hprod hmajor
    (fun t ht => mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 (hrate t ht))
      (Real.exp_pos _).le)
  have hcompare := intervalIntegral.integral_mono_on hab
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hmajor)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 (hint.const_mul (weight a)))
    (fun t ht => mul_le_mul_of_nonneg_right (hwle t ht) (hf t ht))
  rw [intervalIntegral.integral_const_mul] at hcompare
  have hwb : weight b = 1 := by simp only [weight, sub_self, mul_zero, Real.exp_zero]
  change weight b * e b - weight a * e a ≤ _ at hstep
  rw [hwb, one_mul] at hstep
  rw [mul_add]
  exact (sub_le_iff_le_add'.1 (hstep.trans hcompare))

/-- Average the propagated energy over the Lebesgue sections in a positive-length
overlap. The initial energy may be estimated using a different section norm. -/
theorem le_exp_mul_overlap_integrals_of_hasDerivWithinAt
    {e rate u f : ℝ → ℝ} {a b K B : ℝ}
    (hab : a < b) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (he : ContinuousOn e (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivWithinAt e (rate t) (Ioi t) t)
    (hrate : ∀ t ∈ Ioo a b, rate t ≤ K * e t + f t)
    (hu : IntegrableOn u (Icc a b)) (hint : IntegrableOn f (Icc a b))
    (hu₀ : ∀ t ∈ Icc a b, 0 ≤ u t)
    (hup : ∀ t ∈ Icc a b, e t ≤ B * u t)
    (hf : ∀ t ∈ Icc a b, 0 ≤ f t) :
    e b ≤ Real.exp (K * (b - a)) *
      (B / (b - a) * (∫ t in a..b, u t) + ∫ t in a..b, f t) := by
  let C := Real.exp (K * (b - a))
  let F := ∫ t in a..b, f t
  have hpoint (t : ℝ) (ht : t ∈ Icc a b) : e b ≤ C * (B * u t + F) := by
    have hsub := Icc_subset_Icc ht.1 (le_refl b)
    have hsub' := Ioo_subset_Ioo ht.1 (le_refl b)
    have hs := le_exp_mul_add_integral_of_hasDerivWithinAt ht.2 hK (he.mono hsub)
      (fun r hr => hd r (hsub' hr)) (fun r hr => hrate r (hsub' hr))
      (hint.mono_set hsub) (fun r hr => hf r (hsub hr))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2
        (hint.mono_set (Icc_subset_Icc (le_refl a) ht.2)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).2 (hint.mono_set hsub))
    have hfirst := intervalIntegral.integral_nonneg (μ := volume) ht.1
      (fun r hr => hf r (Icc_subset_Icc (le_refl a) ht.2 hr))
    have hlast : (∫ r in t..b, f r) ≤ F := by
      dsimp only [F]
      linarith only [hsplit, hfirst]
    have hsum : e t + (∫ r in t..b, f r) ≤ B * u t + F :=
      add_le_add (hup t ht) hlast
    exact (hs.trans (mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le)).trans
      (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_left ht.1 b) hK))
        (add_nonneg (mul_nonneg hB (hu₀ t ht)) (intervalIntegral.integral_nonneg hab.le hf)))
  have hci : IntervalIntegrable (fun t => C * (B * u t + F)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).2
      (((hu.const_mul B).add (continuousOn_const.integrableOn_Icc (f := fun _ : ℝ => F))).const_mul C)
  have havg := intervalIntegral.integral_mono_on hab.le (intervalIntegrable_const) hci hpoint
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).2 (hu.const_mul B))
      intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at havg
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr hab : 0 < b - a)).mp
  refine havg.trans_eq ?_
  dsimp only [C, F]
  field_simp [sub_ne_zero.mpr hab.ne']

section SymmetricSystem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {D : Submodule ℝ E} {ι ω : Type*} [Fintype ι] [Fintype ω]

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- Energy differentiation for one commuted equation. Skew integration by parts cancels
the tangential derivatives of the word; only the derivatives of the flux coefficients
and the lower-order term and forcing contribute. -/
theorem hasDerivWithinAt_commuted_symmetric_energy
    {A : ℝ → E →L[ℝ] E} {A' : E →L[ℝ] E} {u : ℝ → E} {v g : E}
    {s : Set ℝ} {t T : ℝ} {S : ι → E →L[ℝ] E} {X : ι → D →ₗ[ℝ] E}
    {C : ι → E} {N : ι → ℝ}
    (hA : HasDerivWithinAt A A' s t) (hu : HasDerivWithinAt u v s t)
    (hmass : (A t : E →ₗ[ℝ] E).IsSymmetric)
    (hsym : ∀ i, (S i : E →ₗ[ℝ] E).IsSymmetric)
    (w : D) (hw : (w : E) = u t) (hflux : ∀ i, S i w ∈ D)
    (hskew : ∀ i (x y : D), ⟪X i x, (y : E)⟫ = -⟪(x : E), X i y⟫)
    (hprod : ∀ i, X i ⟨S i w, hflux i⟩ = S i (X i w) + C i)
    (heq : A t v + (∑ i, S i (X i w)) = g)
    (hT : ‖A' (u t)‖ ≤ T * ‖u t‖) (hN : ∀ i, ‖C i‖ ≤ N i * ‖u t‖) :
    HasDerivWithinAt (fun r => ⟪u r, A r (u r)⟫)
      (⟪u t, A' (u t)⟫ + (∑ i, ⟪u t, C i⟫) + 2 * ⟪u t, g⟫) s t ∧
    |⟪u t, A' (u t)⟫ + (∑ i, ⟪u t, C i⟫) + 2 * ⟪u t, g⟫| ≤
      (T + ∑ i, N i) * ‖u t‖ ^ 2 + 2 * ‖g‖ * ‖u t‖ := by
  have hcancel (i : ι) : 2 * ⟪u t, S i (X i w)⟫ = -⟪u t, C i⟫ := by
    have hb := hskew i w ⟨S i w, hflux i⟩
    change ⟪X i w, S i w⟫ = -⟪(w : E), X i ⟨S i w, hflux i⟩⟫ at hb
    have hsymm : ⟪X i w, S i w⟫ = ⟪(w : E), S i (X i w)⟫ :=
      ((hsym i).apply_clm _ _).symm.trans (real_inner_comm _ _)
    rw [hprod, inner_add_right, hsymm, hw] at hb
    linarith only [hb]
  have hpair := congrArg (fun z : E => ⟪u t, z⟫) heq
  simp only [inner_add_right, inner_sum] at hpair
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset ι)) rfl (fun i _ => hcancel i)
  rw [← Finset.mul_sum, Finset.sum_neg_distrib] at hsum
  refine ⟨?_, ?_⟩
  · convert hasDerivWithinAt_symmetric_energy hu hA hmass using 1
    rw [real_inner_comm (A t (u t)) v, hmass.apply_clm (u t) v]
    linarith only [hpair, hsum]
  · have hcoef (z : E) (L : ℝ) (hz : ‖z‖ ≤ L * ‖u t‖) :
        |⟪u t, z⟫| ≤ L * ‖u t‖ ^ 2 :=
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans_eq (by ring))
    have hdiv : |∑ i, ⟪u t, C i⟫| ≤ (∑ i, N i) * ‖u t‖ ^ 2 := by
      rw [Finset.sum_mul]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => hcoef (C i) (N i) (hN i))
    have hforcing : |2 * ⟪u t, g⟫| ≤ 2 * ‖g‖ * ‖u t‖ := by
      rw [abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2), mul_assoc, mul_comm ‖g‖]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two
    exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (hcoef _ _ hT) hdiv)) hforcing)).trans_eq (by ring)

/-- Initial-section estimate for a first-order symmetric system on a tangential
Hilbert space. The norm sums run over all tangential words through the chosen order.
The commuted lower-order terms are bounded as a map from the word family into itself. -/
theorem symmetric_system_word_trace_le_overlap
    {a b μ B T L : ℝ} {N : ι → ℝ}
    {A A' : ℝ → E →L[ℝ] E} {S : ι → ℝ → E →L[ℝ] E}
    {X : ι → D →ₗ[ℝ] E} {u v R g : ω → ℝ → E} {w : ω → ℝ → D}
    {C : ι → ω → ℝ → E}
    (hab : a < b) (hμ : 0 < μ) (hB : 0 ≤ B) (hT : 0 ≤ T) (hN : ∀ i, 0 ≤ N i)
    (hAc : ContinuousOn A (Icc a b)) (huc : ∀ j, ContinuousOn (u j) (Icc a b))
    (hA : ∀ t ∈ Ioo a b, HasDerivWithinAt A (A' t) (Ioi t) t)
    (hu : ∀ t ∈ Ioo a b, ∀ j, HasDerivWithinAt (u j) (v j t) (Ioi t) t)
    (hmass : ∀ t ∈ Ioo a b, (A t : E →ₗ[ℝ] E).IsSymmetric)
    (hsym : ∀ t ∈ Ioo a b, ∀ i, (S i t : E →ₗ[ℝ] E).IsSymmetric)
    (hw : ∀ t ∈ Ioo a b, ∀ j, (w j t : E) = u j t)
    (hflux : ∀ t ∈ Ioo a b, ∀ i j, S i t (w j t) ∈ D)
    (hskew : ∀ i (x y : D), ⟪X i x, (y : E)⟫ = -⟪(x : E), X i y⟫)
    (hprod : ∀ t (ht : t ∈ Ioo a b) i j,
      X i ⟨S i t (w j t), hflux t ht i j⟩ = S i t (X i (w j t)) + C i j t)
    (heq : ∀ t ∈ Ioo a b, ∀ j,
      A t (v j t) + (∑ i, S i t (X i (w j t))) = R j t + g j t)
    (hAn : ∀ t ∈ Icc a b, ‖A t‖ ≤ B) (hAt : ∀ t ∈ Ioo a b, ‖A' t‖ ≤ T)
    (hCn : ∀ t ∈ Ioo a b, ∀ i j, ‖C i j t‖ ≤ N i * ‖u j t‖)
    (hR : ∀ t ∈ Ioo a b, (∑ j, ‖R j t‖ ^ 2) ≤ L ^ 2 * ∑ j, ‖u j t‖ ^ 2)
    (hcoer : ∀ t ∈ Icc a b, ∀ z, μ * ‖z‖ ^ 2 ≤ ⟪z, A t z⟫)
    (hg : IntegrableOn (fun t => ∑ j, ‖g j t‖ ^ 2) (Icc a b)) :
    let K := (T + (∑ i, N i) + 1 + 2 * L ^ 2) / μ
    (∑ j, ‖u j b‖ ^ 2) ≤
      (Real.exp (K * (b - a)) / μ * max (B / (b - a)) 2) *
        ∫ t in a..b, ((∑ j, ‖u j t‖ ^ 2) + (∑ j, ‖g j t‖ ^ 2)) := by
  dsimp only
  let U (t : ℝ) := ∑ j, ‖u j t‖ ^ 2
  let G (t : ℝ) := ∑ j, ‖g j t‖ ^ 2
  let e (t : ℝ) := ∑ j, ⟪u j t, A t (u j t)⟫
  let erate (j : ω) (t : ℝ) := ⟪u j t, A' t (u j t)⟫ +
    (∑ i, ⟪u j t, C i j t⟫) + 2 * ⟪u j t, R j t + g j t⟫
  let K := (T + (∑ i, N i) + 1 + 2 * L ^ 2) / μ
  have hKn : 0 ≤ K := div_nonneg
    (add_nonneg (add_nonneg (add_nonneg hT (Finset.sum_nonneg fun i _ => hN i)) zero_le_one)
      (mul_nonneg zero_le_two (sq_nonneg L))) hμ.le
  have hlo (t : ℝ) (ht : t ∈ Icc a b) : μ * U t ≤ e t := by
    dsimp only [U]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hcoer t ht (u j t)
  have hhi (t : ℝ) (ht : t ∈ Icc a b) : e t ≤ B * U t := by
    dsimp only [U]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc
      _ ≤ |⟪u j t, A t (u j t)⟫| := le_abs_self _
      _ ≤ ‖u j t‖ * ‖A t (u j t)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖u j t‖ * (B * ‖u j t‖) := mul_le_mul_of_nonneg_left
        ((A t).le_of_opNorm_le (hAn t ht) (u j t)) (norm_nonneg _)
      _ = _ := by ring
  have hsingle (t : ℝ) (ht : t ∈ Ioo a b) (j : ω) :=
    hasDerivWithinAt_commuted_symmetric_energy (hA t ht) (hu t ht j) (hmass t ht)
      (hsym t ht) (w j t) (hw t ht j) (fun i => hflux t ht i j) hskew
      (fun i => hprod t ht i j) (heq t ht j) ((A' t).le_of_opNorm_le (hAt t ht) _)
      (fun i => hCn t ht i j)
  have hrate (t : ℝ) (ht : t ∈ Ioo a b) :=
    hasDerivWithinAt_sum_symmetric_word_energy (M := 1)
      (fun j => (hsingle t ht j).1)
      (fun j => by simpa only [mul_one] using (hsingle t ht j).2)
  have hmajor (t : ℝ) (ht : t ∈ Ioo a b) : (∑ j, erate j t) ≤ K * e t + 2 * G t := by
    have hgR : (∑ j, ‖R j t + g j t‖ ^ 2) ≤ 2 * (L ^ 2 * U t) + 2 * G t := by
      change _ ≤ 2 * (L ^ 2 * U t) + 2 * ∑ j, ‖g j t‖ ^ 2
      calc
        (∑ j, ‖R j t + g j t‖ ^ 2) ≤ ∑ j, (2 * ‖R j t‖ ^ 2 + 2 * ‖g j t‖ ^ 2) := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
            (by nlinarith only [sq_nonneg (‖R j t‖ - ‖g j t‖)])
        _ = 2 * (∑ j, ‖R j t‖ ^ 2) + 2 * ∑ j, ‖g j t‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hR t ht) zero_le_two) le_rfl
    have hbound := (le_abs_self (∑ j, erate j t)).trans (hrate t ht).2
    rw [one_pow, one_mul] at hbound
    have hmain := mul_le_mul_of_nonneg_left (hlo t (Ioo_subset_Icc_self ht)) hKn
    have hKμ : K * μ = T + (∑ i, N i) + 1 + 2 * L ^ 2 :=
      div_mul_cancel₀ _ hμ.ne'
    rw [← mul_assoc, hKμ] at hmain
    change (∑ j, erate j t) ≤ _ at hbound
    change (∑ j, erate j t) ≤ (T + (∑ i, N i) + 1) * U t +
      (∑ j, ‖R j t + g j t‖ ^ 2) at hbound
    linarith only [hbound, hgR, hmain]
  have hUc : ContinuousOn U (Icc a b) :=
    continuousOn_finsetSum _ fun j _ => (huc j).norm.pow 2
  have hEc : ContinuousOn e (Icc a b) :=
    continuousOn_finsetSum _ fun j _ => (huc j).inner (hAc.clm_apply (huc j))
  have hzero (t : ℝ) : 0 ≤ U t ∧ 0 ≤ G t :=
    ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, Finset.sum_nonneg fun _ _ => sq_nonneg _⟩
  have havg := le_exp_mul_overlap_integrals_of_hasDerivWithinAt hab hKn hB hEc
    (fun t ht => (hrate t ht).1) hmajor hUc.integrableOn_Icc (hg.const_mul 2)
    (fun t _ => (hzero t).1) hhi (fun t _ => mul_nonneg zero_le_two (hzero t).2)
  rw [intervalIntegral.integral_const_mul] at havg
  have hsum : B / (b - a) * (∫ t in a..b, U t) + 2 * (∫ t in a..b, G t) ≤
      max (B / (b - a)) 2 * ∫ t in a..b, (U t + G t) := by
    rw [intervalIntegral.integral_add (hUc.intervalIntegrable_of_Icc hab.le)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).2 hg),
      mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (intervalIntegral.integral_nonneg_of_forall
        hab.le fun t => (hzero t).1))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (intervalIntegral.integral_nonneg_of_forall
        hab.le fun t => (hzero t).2))
  change U b ≤ (Real.exp (K * (b - a)) / μ * max (B / (b - a)) 2) *
    ∫ t in a..b, (U t + G t)
  calc
    U b ≤ e b / μ := (le_div_iff₀ hμ).2 (by rw [mul_comm]; exact hlo b ⟨hab.le, le_rfl⟩)
    _ ≤ (Real.exp (K * (b - a)) *
        (max (B / (b - a)) 2 * ∫ t in a..b, (U t + G t))) / μ :=
      div_le_div_of_nonneg_right
        (havg.trans (mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le)) hμ.le
    _ = _ := by ring

end SymmetricSystem

section MatrixMultipliers

open Filter
open scoped Matrix NNReal

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
variable {n : Type*} [Fintype n]

private theorem inner_l2MatrixMultiplier_eq_integral {P : X → Matrix n n ℝ} {B : ℝ≥0}
    (hm : ∀ i j, Measurable fun x => P x i j)
    (hb : ∀ x i j, ‖P x i j‖ ≤ B) (u v : L2Array n ν) :
    inner ℝ u (l2MatrixMultiplier hm hb v) =
      ∫ x, (fun i => u i x) ⬝ᵥ (P x *ᵥ fun i => v i x) ∂ν := by
  rw [PiLp.inner_apply]
  simp only [L2.inner_def]
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards [l2MatrixMultiplier_apply_ae hm hb v] with x hx
    simp only [dotProduct, Matrix.mulVec, ← hx, RCLike.inner_apply, conj_trivial, mul_comm]
  · exact fun i _ => L2.integrable_inner (u i) (l2MatrixMultiplier hm hb v i)

/-- Lift pointwise matrix symmetry to a multiplier on tangential sections. -/
theorem isSymmetric_l2MatrixMultiplier {P : X → Matrix n n ℝ} {B : ℝ≥0}
    (hm : ∀ i j, Measurable fun x => P x i j)
    (hb : ∀ x i j, ‖P x i j‖ ≤ B) (hs : ∀ x, (P x).IsSymm) :
    ((l2MatrixMultiplier (μ := ν) hm hb : L2Array n ν →L[ℝ] L2Array n ν) :
      L2Array n ν →ₗ[ℝ] L2Array n ν).IsSymmetric := by
  intro u v
  change inner ℝ (l2MatrixMultiplier hm hb u) v = inner ℝ u (l2MatrixMultiplier hm hb v)
  rw [real_inner_comm v, inner_l2MatrixMultiplier_eq_integral, inner_l2MatrixMultiplier_eq_integral]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simpa only [(hs x).eq] using
      Matrix.dotProduct_transpose_mulVec (P x) (fun i => v i x) (fun i => u i x)

/-- Integrate pointwise coercivity over a tangential section. -/
theorem mul_norm_sq_le_inner_l2MatrixMultiplier {P : X → Matrix n n ℝ} {B : ℝ≥0}
    (hm : ∀ i j, Measurable fun x => P x i j)
    (hb : ∀ x i j, ‖P x i j‖ ≤ B) {μ : ℝ}
    (hc : ∀ x (z : n → ℝ), μ * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (P x *ᵥ z))
    (u : L2Array n ν) :
    μ * ‖u‖ ^ 2 ≤ inner ℝ u (l2MatrixMultiplier hm hb u) := by
  have integ (v : L2Array n ν) :
      Integrable (fun x => ∑ i, inner ℝ (u i x) (v i x)) ν :=
    integrable_finsetSum _ fun i _ => L2.integrable_inner _ _
  have hrewrite : Integrable (fun x => (fun i => u i x) ⬝ᵥ (P x *ᵥ fun i => u i x)) ν := by
    apply (integ (l2MatrixMultiplier hm hb u)).congr
    filter_upwards [l2MatrixMultiplier_apply_ae hm hb u] with x hx
    simp only [dotProduct, Matrix.mulVec, ← hx, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp only [L2.inner_def]
  rw [← integral_finsetSum _ (fun i _ => L2.integrable_inner (u i) (u i)),
    ← integral_const_mul, inner_l2MatrixMultiplier_eq_integral]
  refine integral_mono ((integ u).const_mul μ) hrewrite (fun x => ?_)
  simpa only [RCLike.inner_apply, conj_trivial, pow_two] using hc x (fun i => u i x)

end MatrixMultipliers

section FiniteGraph

open scoped Matrix NNReal

/-- The potential contributes an identity block to the normal mass. -/
@[expose] noncomputable def finiteGraphPotentialMass
    (A : ℝ) (N : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of <| Fin.cases (Fin.cases 1 fun _ => 0)
    (fun i => Fin.cases 0 (finiteGraphMass A N i))

/-- The potential has a zero tangential principal block. -/
@[expose] noncomputable def finiteGraphPotentialPrincipal
    (ε η A b : ℝ) (T : Fin 4 → ℝ) (N : Matrix (Fin 4) (Fin 4) ℝ)
    (k : Fin 4) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of <| Fin.cases (fun _ => 0)
    (fun i => Fin.cases 0 (finiteGraphPrincipal ε η A b T N k i))

/-- Symmetry of both graph normalizations with the potential included. -/
theorem finite_graph_potential_symmetrizer_isSymm
    (mode : FiniteGraphNormalization) (ε d A : ℝ) (T : Fin 4 → ℝ)
    {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M.IsSymm) :
    let N := finiteGraphModifiedMatrix ε (mode.eta ε) A (mode.b ε d) T M
    (finiteGraphPotentialMass A N).IsSymm ∧
      ∀ k, (finiteGraphPotentialPrincipal ε (mode.eta ε) A (mode.b ε d) T N k).IsSymm := by
  dsimp only
  obtain ⟨hm, hp⟩ := finite_graph_symmetrizer_isSymm mode ε d A T hM
  constructor
  · apply Matrix.IsSymm.ext
    intro i j
    refine Fin.cases (Fin.cases ?_ (fun _ => ?_) j)
      (fun i => Fin.cases ?_ (fun j => ?_) j) i
    all_goals simp only [finiteGraphPotentialMass, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
    exact hm.apply _ _
  · intro k
    apply Matrix.IsSymm.ext
    intro i j
    refine Fin.cases (Fin.cases ?_ (fun _ => ?_) j)
      (fun i => Fin.cases ?_ (fun j => ?_) j) i
    all_goals simp only [finiteGraphPotentialPrincipal, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
    exact (hp k).apply _ _

/-- The graph mass controls all five first-order coordinates and the potential
with a common positive lower bound in either normalization. -/
theorem finite_graph_potential_mass_quadratic_lower
    (mode : FiniteGraphNormalization) {ε d d₀ A a C_A C_B δ : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hd₀ : 0 < d₀) (hd : d₀ ≤ d)
    (ha : a ≤ A) (hA : |A| ≤ C_A)
    (XB : Fin 3 → ℝ) (T : Fin 4 → ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hB : ∀ i, |XB i| ≤ C_B * ε ^ 2)
    (hT : ∀ i, |T i - finiteGraphTransport ε d XB i| ≤ δ)
    (hM : ∀ i j, |M i j - finiteGraphSpatialIdentity i j| ≤ δ)
    (hsmall : δ / ε ^ 4 + 2 * δ / d₀ + C_A * ε ^ 4 + C_B * ε ^ 3 / 2 ≤ 1 / 8)
    (z : Fin 6 → ℝ) :
    min a (1 / 2) * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (finiteGraphPotentialMass A
        (finiteGraphModifiedMatrix ε (mode.eta ε) A (mode.b ε d) T M) *ᵥ z) := by
  let Q := finiteGraphMass A (finiteGraphModifiedMatrix ε (mode.eta ε) A (mode.b ε d) T M)
  have hparts : z ⬝ᵥ (finiteGraphPotentialMass A
        (finiteGraphModifiedMatrix ε (mode.eta ε) A (mode.b ε d) T M) *ᵥ z) =
      z 0 ^ 2 + (fun i : Fin 5 => z i.succ) ⬝ᵥ (Q *ᵥ fun i => z i.succ) := by
    unfold dotProduct
    rw [Fin.sum_univ_succ]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ (n := 5),
      finiteGraphPotentialMass, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
      one_mul, zero_mul, Finset.sum_const_zero, add_zero, zero_add, pow_two, Q]
  rw [hparts, Fin.sum_univ_succ, mul_add]
  refine add_le_add (mul_le_of_le_one_left (sq_nonneg _) ((min_le_right _ _).trans (by norm_num))) ?_
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans
    (finite_graph_mass_quadratic_lower mode hε hε₁ hd₀ hd ha hA XB T M hB hT hM hsmall
      (fun i => z i.succ))

/-- Normal coefficient of the finite graph equations on velocity, gradient and potential. -/
@[expose] noncomputable def finiteGraphOverlapMass (mode : FiniteGraphNormalization)
    (ε d A : ℝ) (T : Fin 4 → ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) :=
  finiteGraphPotentialMass A (finiteGraphModifiedMatrix ε (mode.eta ε) A (mode.b ε d) T M)

/-- Tangential principal coefficient in direction k for the augmented graph equations. -/
@[expose] noncomputable def finiteGraphOverlapFlux (mode : FiniteGraphNormalization)
    (ε d A : ℝ) (T : Fin 4 → ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 4) :=
  finiteGraphPotentialPrincipal ε (mode.eta ε) A (mode.b ε d) T
    (finiteGraphModifiedMatrix ε (mode.eta ε) A (mode.b ε d) T M) k

/-- The coefficients of the augmented linearized system, with entrywise
bounds for multiplication on tangential sections. -/
structure FiniteGraphOverlapCoefficients (X : Type*) [MeasurableSpace X] where
  mode : FiniteGraphNormalization
  ε : ℝ
  d : ℝ → X → ℝ
  A : ℝ → X → ℝ
  T : ℝ → X → Fin 4 → ℝ
  M : ℝ → X → Matrix (Fin 4) (Fin 4) ℝ
  massBound : ℝ≥0
  fluxBound : ℝ≥0
  massMeasurable : ∀ t i j, Measurable fun x =>
    finiteGraphOverlapMass mode ε (d t x) (A t x) (T t x) (M t x) i j
  massBounded : ∀ t x i j,
    ‖finiteGraphOverlapMass mode ε (d t x) (A t x) (T t x) (M t x) i j‖ ≤ massBound
  fluxMeasurable : ∀ k t i j, Measurable fun x =>
    finiteGraphOverlapFlux mode ε (d t x) (A t x) (T t x) (M t x) k i j
  fluxBounded : ∀ k t x i j,
    ‖finiteGraphOverlapFlux mode ε (d t x) (A t x) (T t x) (M t x) k i j‖ ≤ fluxBound

namespace FiniteGraphOverlapCoefficients

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

/-- The normal matrix acts by pointwise multiplication on a tangential section. -/
noncomputable def mass (P : FiniteGraphOverlapCoefficients X) (t : ℝ) :
    L2Array (Fin 6) ν →L[ℝ] L2Array (Fin 6) ν :=
  l2MatrixMultiplier (P.massMeasurable t) (P.massBounded t)

/-- Tangential flux in direction k acts by pointwise multiplication. -/
noncomputable def flux (P : FiniteGraphOverlapCoefficients X) (k : Fin 4) (t : ℝ) :
    L2Array (Fin 6) ν →L[ℝ] L2Array (Fin 6) ν :=
  l2MatrixMultiplier (P.fluxMeasurable k t) (P.fluxBounded k t)

/-- Pointwise graph symmetry gives symmetric mass and flux operators. -/
theorem symmetric (P : FiniteGraphOverlapCoefficients X) (t : ℝ)
    (hM : ∀ x, (P.M t x).IsSymm) :
    ((P.mass (ν := ν) t : L2Array (Fin 6) ν →L[ℝ] L2Array (Fin 6) ν) :
      L2Array (Fin 6) ν →ₗ[ℝ] L2Array (Fin 6) ν).IsSymmetric ∧
    ∀ k, ((P.flux (ν := ν) k t : L2Array (Fin 6) ν →L[ℝ] L2Array (Fin 6) ν) :
      L2Array (Fin 6) ν →ₗ[ℝ] L2Array (Fin 6) ν).IsSymmetric := by
  unfold mass flux
  exact ⟨isSymmetric_l2MatrixMultiplier (P.massMeasurable t) (P.massBounded t) fun x =>
    (finite_graph_potential_symmetrizer_isSymm P.mode P.ε (P.d t x) (P.A t x)
      (P.T t x) (hM x)).1,
    fun k => isSymmetric_l2MatrixMultiplier (P.fluxMeasurable k t) (P.fluxBounded k t) fun x =>
      (finite_graph_potential_symmetrizer_isSymm P.mode P.ε (P.d t x) (P.A t x)
        (P.T t x) (hM x)).2 k⟩

/-- The finite-inertia estimate gives coercivity on the entire tangential section. -/
theorem mass_coercive (P : FiniteGraphOverlapCoefficients X) (t : ℝ)
    {d₀ a C_A C_B δ : ℝ} (XB : X → Fin 3 → ℝ)
    (hε : 0 < P.ε) (hε₁ : P.ε ≤ 1) (hd₀ : 0 < d₀)
    (hd : ∀ x, d₀ ≤ P.d t x) (ha : ∀ x, a ≤ P.A t x) (hA : ∀ x, |P.A t x| ≤ C_A)
    (hXB : ∀ x i, |XB x i| ≤ C_B * P.ε ^ 2)
    (hT : ∀ x i, |P.T t x i - finiteGraphTransport P.ε (P.d t x) (XB x) i| ≤ δ)
    (hM : ∀ x i j, |P.M t x i j - finiteGraphSpatialIdentity i j| ≤ δ)
    (hsmall : δ / P.ε ^ 4 + 2 * δ / d₀ + C_A * P.ε ^ 4 + C_B * P.ε ^ 3 / 2 ≤ 1 / 8)
    (z : L2Array (Fin 6) ν) :
    min a (1 / 2) * ‖z‖ ^ 2 ≤ inner ℝ z (P.mass t z) := by
  unfold mass
  exact mul_norm_sq_le_inner_l2MatrixMultiplier (P.massMeasurable t) (P.massBounded t)
    (fun x y => finite_graph_potential_mass_quadratic_lower P.mode hε hε₁ hd₀ (hd x)
      (ha x) (hA x) (XB x) (P.T t x) (P.M t x) (hXB x) (hT x) (hM x) hsmall y) z

/-- The mass operator norm is bounded by six times the entrywise bound. -/
theorem norm_mass_le (P : FiniteGraphOverlapCoefficients X) (t : ℝ) :
    ‖P.mass (ν := ν) t‖ ≤ 6 * (P.massBound : ℝ) := by
  unfold mass
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using
    norm_l2MatrixMultiplier_le (μ := ν) (P.massMeasurable t) (P.massBounded t)

end FiniteGraphOverlapCoefficients

variable {X ω : Type*} [MeasurableSpace X] [Fintype ω] {ν : Measure X}

local notation "Section" => L2Array (Fin 6) ν

/-- Lossless trace at the right endpoint of the exact overlap for the linearized
finite graph system in commuted form. Each word contains the potential followed
by the shifted velocity and four rescaled gradients. The bounded operator Q
collects the commuted lower-order terms on the tangential word family. -/
theorem finite_graph_word_trace_le_overlap
    (P : FiniteGraphOverlapCoefficients X)
    {D : Submodule ℝ Section} {Y : Fin 4 → D →ₗ[ℝ] Section}
    {r₀ r₁ d₀ a C_A C_B δ T₀ L : ℝ} {J : Fin 4 → ℝ} {XB : ℝ → X → Fin 3 → ℝ}
    {A' : ℝ → Section →L[ℝ] Section} {S' : Fin 4 → ℝ → Section →L[ℝ] Section}
    {Q : ℝ → PiLp 2 (fun _ : ω => Section) →L[ℝ] PiLp 2 (fun _ : ω => Section)}
    {u v g : ω → ℝ → Section} {w : ω → ℝ → D}
    (hr : r₀ < r₁) (hε : 0 < P.ε) (hε₁ : P.ε ≤ 1) (hd₀ : 0 < d₀) (ha : 0 < a)
    (hd : ∀ t ∈ Icc r₀ r₁, ∀ x, d₀ ≤ P.d t x)
    (hA₀ : ∀ t ∈ Icc r₀ r₁, ∀ x, a ≤ P.A t x)
    (hA₁ : ∀ t ∈ Icc r₀ r₁, ∀ x, |P.A t x| ≤ C_A)
    (hXB : ∀ t ∈ Icc r₀ r₁, ∀ x i, |XB t x i| ≤ C_B * P.ε ^ 2)
    (hT : ∀ t ∈ Icc r₀ r₁, ∀ x i,
      |P.T t x i - finiteGraphTransport P.ε (P.d t x) (XB t x) i| ≤ δ)
    (hM : ∀ t ∈ Icc r₀ r₁, ∀ x i j, |P.M t x i j - finiteGraphSpatialIdentity i j| ≤ δ)
    (hMs : ∀ t ∈ Icc r₀ r₁, ∀ x, (P.M t x).IsSymm)
    (hsmall : δ / P.ε ^ 4 + 2 * δ / d₀ + C_A * P.ε ^ 4 + C_B * P.ε ^ 3 / 2 ≤ 1 / 8)
    (hT₀ : 0 ≤ T₀) (hJ : ∀ k, 0 ≤ J k)
    (hAc : ContinuousOn (P.mass (ν := ν)) (Icc r₀ r₁))
    (huc : ∀ j, ContinuousOn (u j) (Icc r₀ r₁))
    (hAd : ∀ t ∈ Ioo r₀ r₁, HasDerivWithinAt P.mass (A' t) (Ioi t) t)
    (hu : ∀ t ∈ Ioo r₀ r₁, ∀ j, HasDerivWithinAt (u j) (v j t) (Ioi t) t)
    (hw : ∀ t ∈ Ioo r₀ r₁, ∀ j, (w j t : Section) = u j t)
    (hflux : ∀ t ∈ Ioo r₀ r₁, ∀ k j, P.flux k t (w j t) ∈ D)
    (hskew : ∀ k (x y : D), inner ℝ (Y k x) (y : Section) = -inner ℝ (x : Section) (Y k y))
    (hprod : ∀ t (ht : t ∈ Ioo r₀ r₁) k j,
      Y k ⟨P.flux k t (w j t), hflux t ht k j⟩ = P.flux k t (Y k (w j t)) + S' k t (u j t))
    (heq : ∀ t ∈ Ioo r₀ r₁, ∀ j,
      P.mass t (v j t) + (∑ k, P.flux k t (Y k (w j t))) =
        Q t (WithLp.toLp 2 (fun j => u j t)) j + g j t)
    (hAt : ∀ t ∈ Ioo r₀ r₁, ‖A' t‖ ≤ T₀)
    (hSt : ∀ t ∈ Ioo r₀ r₁, ∀ k, ‖S' k t‖ ≤ J k)
    (hQ : ∀ t ∈ Ioo r₀ r₁, ‖Q t‖ ≤ L)
    (hg : IntegrableOn (fun t => ∑ j, ‖g j t‖ ^ 2) (Icc r₀ r₁)) :
    let μ : ℝ := min a (1 / 2)
    let K : ℝ := (T₀ + (∑ k, J k) + 1 + 2 * L ^ 2) / μ
    (∑ j, ‖u j r₁‖ ^ 2) ≤
      (Real.exp (K * (r₁ - r₀)) / μ * max (6 * (P.massBound : ℝ) / (r₁ - r₀)) 2) *
        ∫ t in r₀..r₁, ((∑ j, ‖u j t‖ ^ 2) + (∑ j, ‖g j t‖ ^ 2)) := by
  have hμ : 0 < min a (1 / 2) := lt_min ha (by norm_num)
  have hmass t (ht : t ∈ Ioo r₀ r₁) := (P.symmetric (ν := ν) t (hMs t (Ioo_subset_Icc_self ht))).1
  have hsym t (ht : t ∈ Ioo r₀ r₁) := (P.symmetric (ν := ν) t (hMs t (Ioo_subset_Icc_self ht))).2
  have hcoer t (ht : t ∈ Icc r₀ r₁) := P.mass_coercive (ν := ν) t (XB t) hε hε₁ hd₀
    (hd t ht) (hA₀ t ht) (hA₁ t ht) (hXB t ht) (hT t ht) (hM t ht) hsmall
  have hR (t : ℝ) (ht : t ∈ Ioo r₀ r₁) :
      (∑ j, ‖Q t (WithLp.toLp 2 (fun j => u j t)) j‖ ^ 2) ≤ L ^ 2 * ∑ j, ‖u j t‖ ^ 2 := by
    have hb := pow_le_pow_left₀ (norm_nonneg _)
      ((Q t).le_of_opNorm_le (hQ t ht) (WithLp.toLp 2 (fun j => u j t))) 2
    simpa only [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.toLp_apply] using hb
  exact symmetric_system_word_trace_le_overlap hr hμ
    (mul_nonneg (by norm_num) P.massBound.coe_nonneg) hT₀ hJ
    hAc huc hAd hu hmass hsym hw hflux hskew hprod heq
    (fun t _ => P.norm_mass_le t) hAt (fun t ht k j => (S' k t).le_of_opNorm_le (hSt t ht k) _)
    hR hcoer hg

end FiniteGraph

end NLW

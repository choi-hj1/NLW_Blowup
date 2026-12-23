module

public import NLW.Acoustic.FinitePhysicalTwoSidedWords
public import NLW.Analysis.DiniGronwall
import all NLW.Acoustic.FiniteNonlinearUniqueness

/-! # L2 stability for finite nonlinear acoustic evolutions

For two finite acoustic solutions on the same compact interval `[a, b]` with
the same background `B`, the difference `w = u - v` satisfies the shifted
acoustic difference equation from `FiniteNonlinearUniqueness` with a residual
bounded by `L * ‖w‖` via the local Lipschitz bound on the extended
coefficients over the compact range.

Pairing with `w` and applying the forced Grönwall inequality
`le_exp_mul_add_integral_of_upper_right_dini_le` from `DiniGronwall` yields
an L2 stability estimate with exponential growth in `t - a`, and an additive
`C * η` term when the two equations differ by a source of L2 norm at most `η`.
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped BigOperators ContDiff InnerProductSpace Matrix NNReal Topology

local notation "X" => OuterTorus × UnitSphere
local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "lift" => shiftedAcousticArrayToL2
local notation "mult" => continuousMatrixMultiplier (ν := outerTransverseMeasure)
local notation "act" => acousticContinuousMatrixAction
local notation "flow" => finiteAcousticTangentialFlow

private theorem sqrt_add_le_add_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h1 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  have h2 : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy
  nlinarith only [h1, h2, mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

private theorem acoustic_energy_deriv_and_bound
    {a b c K B L J η : ℝ} {w v r g : ℝ → H} {d : Letter → ℝ → H}
    {A A' : ℝ → H →L[ℝ] H} {S S' : Letter → ℝ → H →L[ℝ] H}
    (hc : 0 < c) (hK : 0 ≤ K) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hwd : ∀ t ∈ Ioo a b, HasDerivAt w (v t) t)
    (hAd : ∀ t ∈ Ioo a b, HasDerivAt A (A' t) t)
    (hcoer : ∀ t ∈ Icc a b, ∀ z, c * ‖z‖ ^ 2 ≤ inner ℝ z (A t z))
    (hAs : ∀ t ∈ Ioo a b, (A t : H →ₗ[ℝ] H).IsSymmetric)
    (hSs : ∀ t ∈ Ioo a b, ∀ j, (S j t : H →ₗ[ℝ] H).IsSymmetric)
    (hSd : ∀ t ∈ Ioo a b, ∀ j, HasShiftedCoefficientDeriv J j (S j t) (S' j t))
    (hwdx : ∀ t ∈ Ioo a b, ∀ j, HasShiftedAcousticTangentialDeriv J j (w t) (d j t))
    (heq : ∀ t ∈ Ioo a b, A t (v t) + ∑ j, S j t (d j t) = r t + g t)
    (hAb : ∀ t ∈ Ioo a b, ‖A' t‖ ≤ K)
    (hSb : ∀ t ∈ Ioo a b, ∀ j, ‖S' j t‖ ≤ B)
    (hr : ∀ t ∈ Ioo a b, ‖r t‖ ≤ L * ‖w t‖)
    (hg : ∀ t ∈ Ioo a b, ‖g t‖ ≤ η) :
    let e := fun t => inner ℝ (w t) (A t (w t))
    let M := (K + 5 * B + 2 * L + 1) / c
    ∀ t ∈ Ioo a b, HasDerivAt e (deriv e t) t ∧ deriv e t ≤ M * e t + η ^ 2 := by
  intro e M t ht
  let k := inner ℝ (w t) (A' t (w t)) + ∑ j, inner ℝ (w t) (S' j t (w t)) +
    2 * inner ℝ (w t) (r t + g t)
  have hk : HasDerivAt e k t := by
    have hcancel (j : Letter) : 2 * inner ℝ (w t) (S j t (d j t)) =
        -inner ℝ (w t) (S' j t (w t)) := by
      have hh := (hwdx t ht j).inner_eq_neg (shifted_coeff_mul_deriv (hSd t ht j) (hwdx t ht j))
      have hsymm : inner ℝ (d j t) (S j t (w t)) = inner ℝ (w t) (S j t (d j t)) :=
        ((hSs t ht j).apply_clm _ _).symm.trans (real_inner_comm _ _)
      rw [hsymm, inner_add_right] at hh
      linarith
    have hpair := congrArg (fun z : H => inner ℝ (w t) z) (heq t ht)
    simp only [inner_add_right, inner_sum] at hpair
    have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset Letter)) rfl (fun j _ => hcancel j)
    rw [← Finset.mul_sum, Finset.sum_neg_distrib] at hsum
    have henergy := hasDerivWithinAt_symmetric_energy (hwd t ht).hasDerivWithinAt
      (s := Set.univ) (hAd t ht).hasDerivWithinAt (hAs t ht)
    apply hasDerivWithinAt_univ.mp
    convert henergy using 1
    rw [real_inner_comm (A t (w t)) (v t), (hAs t ht).apply_clm (w t) (v t)]
    simp only [k, inner_add_right]
    linarith
  rw [hk.deriv]
  refine ⟨hk, ?_⟩
  have hcoef (F : H →L[ℝ] H) (N : ℝ) (hN : ‖F‖ ≤ N) :
      inner ℝ (w t) (F (w t)) ≤ N * ‖w t‖ ^ 2 :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (F.le_of_opNorm_le hN _) (norm_nonneg _)).trans_eq (by ring)))
  have hdiv : ∑ j, inner ℝ (w t) (S' j t (w t)) ≤ 5 * B * ‖w t‖ ^ 2 := by
    calc
      _ ≤ ∑ _ : Letter, B * ‖w t‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => hcoef _ _ (hSb t ht j)
      _ = _ := by simp [mul_assoc]
  have hrpair : inner ℝ (w t) (r t) ≤ L * ‖w t‖ ^ 2 :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (hr t ht) (norm_nonneg _)).trans_eq (by ring)))
  have hgpair : 2 * inner ℝ (w t) (g t) ≤ ‖w t‖ ^ 2 + η ^ 2 := by
    have h1 : inner ℝ (w t) (g t) ≤ ‖w t‖ * η :=
      (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hg t ht) (norm_nonneg _)))
    nlinarith only [h1, sq_nonneg (‖w t‖ - η)]
  have hM : 0 ≤ M := by
    dsimp only [M]
    positivity
  have hmul := mul_le_mul_of_nonneg_left (hcoer t (Ioo_subset_Icc_self ht) (w t)) hM
  change M * (c * ‖w t‖ ^ 2) ≤ M * e t at hmul
  rw [← mul_assoc, show M * c = K + 5 * B + 2 * L + 1 from div_mul_cancel₀ _ hc.ne'] at hmul
  dsimp only [k]
  rw [inner_add_right]
  nlinarith only [hcoef _ _ (hAb t ht), hdiv, hrpair, hgpair, hmul]

/-- Forced acoustic energy estimate obtained from
`le_exp_mul_add_integral_of_upper_right_dini_le` in `NLW.Analysis.DiniGronwall`. -/
theorem shifted_acoustic_energy_le_of_forcing
    {a b c K B L J η : ℝ} {w v r g : ℝ → H} {d : Letter → ℝ → H}
    {A A' : ℝ → H →L[ℝ] H} {S S' : Letter → ℝ → H →L[ℝ] H}
    (hs : a ≤ b) (hc : 0 < c) (hK : 0 ≤ K) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hw : ContinuousOn w (Icc a b)) (hA : ContinuousOn A (Icc a b))
    (hwd : ∀ t ∈ Ioo a b, HasDerivAt w (v t) t)
    (hAd : ∀ t ∈ Ioo a b, HasDerivAt A (A' t) t)
    (hcoer : ∀ t ∈ Icc a b, ∀ z, c * ‖z‖ ^ 2 ≤ inner ℝ z (A t z))
    (hAs : ∀ t ∈ Ioo a b, (A t : H →ₗ[ℝ] H).IsSymmetric)
    (hSs : ∀ t ∈ Ioo a b, ∀ j, (S j t : H →ₗ[ℝ] H).IsSymmetric)
    (hSd : ∀ t ∈ Ioo a b, ∀ j, HasShiftedCoefficientDeriv J j (S j t) (S' j t))
    (hwdx : ∀ t ∈ Ioo a b, ∀ j, HasShiftedAcousticTangentialDeriv J j (w t) (d j t))
    (heq : ∀ t ∈ Ioo a b, A t (v t) + ∑ j, S j t (d j t) = r t + g t)
    (hAb : ∀ t ∈ Ioo a b, ‖A' t‖ ≤ K)
    (hSb : ∀ t ∈ Ioo a b, ∀ j, ‖S' j t‖ ≤ B)
    (hr : ∀ t ∈ Ioo a b, ‖r t‖ ≤ L * ‖w t‖)
    (hg : ∀ t ∈ Ioo a b, ‖g t‖ ≤ η) :
    let e := fun t => inner ℝ (w t) (A t (w t))
    let M := (K + 5 * B + 2 * L + 1) / c
    ∀ t ∈ Icc a b,
      e t ≤ Real.exp (M * (t - a)) * e a + (t - a) * Real.exp (M * (t - a)) * η ^ 2 := by
  intro e M t ht
  have he : ContinuousOn e (Icc a b) := hw.inner (hA.clm_apply hw)
  have hM : 0 ≤ M := by
    dsimp only [M]
    positivity
  have hrate := acoustic_energy_deriv_and_bound hc hK hB hL hwd hAd hcoer hAs hSs
    hSd hwdx heq hAb hSb hr hg
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · simp only [sub_self, mul_zero, Real.exp_zero, zero_mul, add_zero, one_mul, le_refl]
  have hgron (a' : ℝ) (ha' : a' ∈ Ioo a t) :
      e t ≤ Real.exp (M * (t - a')) * e a' + (t - a) * Real.exp (M * (t - a)) * η ^ 2 := by
    have hsub : Icc a' t ⊆ Icc a b := fun x hx =>
      ⟨ha'.1.le.trans hx.1, hx.2.trans ht.2⟩
    have hD (s : ℝ) (hs' : s ∈ Ico a' t) (q : ℝ) (hq : M * e s + η ^ 2 < q) :
        ∀ᶠ z in 𝓝[>] s, slope e s z < q := by
      have hsIoo : s ∈ Ioo a b := ⟨ha'.1.trans_le hs'.1, hs'.2.trans_le ht.2⟩
      have hds := hrate s hsIoo
      have hlim : Tendsto (slope e s) (𝓝[>] s) (𝓝 (deriv e s)) :=
        (hasDerivAt_iff_tendsto_slope_left_right.mp hds.1).2
      exact hlim (Iio_mem_nhds (hds.2.trans_lt hq))
    have h1 := le_exp_mul_add_integral_of_upper_right_dini_le
      (f := e) (g := fun _ => η ^ 2) (a := a') (b := t) (K := M)
      (he.mono hsub) continuousOn_const hD t (right_mem_Icc.mpr ha'.2.le)
    have hint : ∫ s in a'..t, Real.exp (M * (t - s)) * η ^ 2 ≤
        (t - a) * Real.exp (M * (t - a)) * η ^ 2 := by
      have hle : ∫ s in a'..t, Real.exp (M * (t - s)) * η ^ 2 ≤
          ∫ _s in a'..t, Real.exp (M * (t - a)) * η ^ 2 := by
        apply intervalIntegral.integral_mono_on ha'.2.le
        · exact ((Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.sub continuous_id))).mul
            continuous_const).intervalIntegrable _ _
        · exact intervalIntegrable_const
        · intro s hs'
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg η)
          exact Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (by linarith [ha'.1, hs'.1]) hM)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      have hta : t - a' ≤ t - a := by linarith [ha'.1]
      calc
        ∫ s in a'..t, Real.exp (M * (t - s)) * η ^ 2
            ≤ (t - a') * (Real.exp (M * (t - a)) * η ^ 2) := hle
        _ ≤ (t - a) * (Real.exp (M * (t - a)) * η ^ 2) :=
            mul_le_mul_of_nonneg_right hta (mul_nonneg (Real.exp_nonneg _) (sq_nonneg η))
        _ = (t - a) * Real.exp (M * (t - a)) * η ^ 2 := (mul_assoc _ _ _).symm
    exact h1.trans (add_le_add le_rfl hint)
  have hct : ContinuousWithinAt (fun a' => Real.exp (M * (t - a')) * e a') (Icc a b) a :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).continuousWithinAt.mul
      (he a (left_mem_Icc.mpr hs))
  have hlim : Tendsto (fun a' => Real.exp (M * (t - a')) * e a') (𝓝[>] a)
      (𝓝 (Real.exp (M * (t - a)) * e a)) :=
    hct.tendsto.mono_left (nhdsWithin_le_iff.mpr (by
      filter_upwards [Ioo_mem_nhdsGT (hat.trans_le ht.2)] with x hx
      exact Ioo_subset_Icc_self hx))
  have hev : ∀ᶠ a' in 𝓝[>] a,
      e t ≤ Real.exp (M * (t - a')) * e a' + (t - a) * Real.exp (M * (t - a)) * η ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT hat] with a' ha'
    exact hgron a' ha'
  exact ge_of_tendsto (hlim.add_const _) hev

/-- L2 norm stability estimate with forcing of norm at most `η`. -/
theorem shifted_acoustic_norm_le_of_forcing
    {a b c Λ K B L J η : ℝ} {w v r g : ℝ → H} {d : Letter → ℝ → H}
    {A A' : ℝ → H →L[ℝ] H} {S S' : Letter → ℝ → H →L[ℝ] H}
    (hs : a ≤ b) (hc : 0 < c) (hΛ : 0 ≤ Λ) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hL : 0 ≤ L) (hη : 0 ≤ η)
    (hw : ContinuousOn w (Icc a b)) (hA : ContinuousOn A (Icc a b))
    (hwd : ∀ t ∈ Ioo a b, HasDerivAt w (v t) t)
    (hAd : ∀ t ∈ Ioo a b, HasDerivAt A (A' t) t)
    (hcoer : ∀ t ∈ Icc a b, ∀ z, c * ‖z‖ ^ 2 ≤ inner ℝ z (A t z))
    (hAup : ∀ t ∈ Icc a b, ‖A t‖ ≤ Λ)
    (hAs : ∀ t ∈ Ioo a b, (A t : H →ₗ[ℝ] H).IsSymmetric)
    (hSs : ∀ t ∈ Ioo a b, ∀ j, (S j t : H →ₗ[ℝ] H).IsSymmetric)
    (hSd : ∀ t ∈ Ioo a b, ∀ j, HasShiftedCoefficientDeriv J j (S j t) (S' j t))
    (hwdx : ∀ t ∈ Ioo a b, ∀ j, HasShiftedAcousticTangentialDeriv J j (w t) (d j t))
    (heq : ∀ t ∈ Ioo a b, A t (v t) + ∑ j, S j t (d j t) = r t + g t)
    (hAb : ∀ t ∈ Ioo a b, ‖A' t‖ ≤ K)
    (hSb : ∀ t ∈ Ioo a b, ∀ j, ‖S' j t‖ ≤ B)
    (hr : ∀ t ∈ Ioo a b, ‖r t‖ ≤ L * ‖w t‖)
    (hg : ∀ t ∈ Ioo a b, ‖g t‖ ≤ η) :
    let M := (K + 5 * B + 2 * L + 1) / c
    ∀ t ∈ Icc a b,
      ‖w t‖ ≤ Real.sqrt (Λ / c) * Real.exp ((M / 2) * (t - a)) * ‖w a‖ +
        Real.sqrt ((b - a) / c) * Real.exp ((M / 2) * (b - a)) * η := by
  intro M t ht
  have hM : 0 ≤ M := by
    dsimp only [M]
    positivity
  have he := shifted_acoustic_energy_le_of_forcing hs hc hK hB hL hw hA hwd hAd hcoer
    hAs hSs hSd hwdx heq hAb hSb hr hg t ht
  have hea : inner ℝ (w a) (A a (w a)) ≤ Λ * ‖w a‖ ^ 2 :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left ((A a).le_of_opNorm_le (hAup a (left_mem_Icc.mpr hs)) _)
        (norm_nonneg _)).trans_eq (by ring)))
  have hta_le : (t - a) * Real.exp (M * (t - a)) ≤ (b - a) * Real.exp (M * (b - a)) :=
    mul_le_mul (by linarith [ht.2])
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hM))
      (Real.exp_nonneg _) (sub_nonneg.mpr hs)
  have hsq : ‖w t‖ ^ 2 ≤
      (Λ / c) * Real.exp (M * (t - a)) * ‖w a‖ ^ 2 +
      ((b - a) / c) * Real.exp (M * (b - a)) * η ^ 2 := by
    have h1 : c * ‖w t‖ ^ 2 ≤
        Real.exp (M * (t - a)) * (Λ * ‖w a‖ ^ 2) +
        (b - a) * Real.exp (M * (b - a)) * η ^ 2 :=
      (hcoer t ht (w t)).trans (he.trans (add_le_add
        (mul_le_mul_of_nonneg_left hea (Real.exp_nonneg _))
        (mul_le_mul_of_nonneg_right hta_le (sq_nonneg η))))
    have h2 := div_le_div_of_nonneg_right h1 hc.le
    rw [mul_div_cancel_left₀ _ hc.ne'] at h2
    calc
      ‖w t‖ ^ 2 ≤ (Real.exp (M * (t - a)) * (Λ * ‖w a‖ ^ 2) +
          (b - a) * Real.exp (M * (b - a)) * η ^ 2) / c := h2
      _ = _ := by ring
  have hroot := (Real.sqrt_sq (norm_nonneg (w t))).symm.trans_le
    ((Real.sqrt_le_sqrt hsq).trans (sqrt_add_le_add_sqrt (by positivity) (by positivity)))
  have hexp_sq (s : ℝ) : Real.sqrt (Real.exp (M * s)) = Real.exp ((M / 2) * s) := by
    rw [show M * s = ((M / 2) * s) * 2 by ring, Real.exp_mul,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.sqrt_sq (Real.exp_nonneg _)]
  have hterm1 : Real.sqrt ((Λ / c) * Real.exp (M * (t - a)) * ‖w a‖ ^ 2) =
      Real.sqrt (Λ / c) * Real.exp ((M / 2) * (t - a)) * ‖w a‖ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      hexp_sq (t - a), Real.sqrt_sq (norm_nonneg _)]
  have hterm2 : Real.sqrt (((b - a) / c) * Real.exp (M * (b - a)) * η ^ 2) =
      Real.sqrt ((b - a) / c) * Real.exp ((M / 2) * (b - a)) * η := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      hexp_sq (b - a), Real.sqrt_sq hη]
  rw [hterm1, hterm2] at hroot
  exact hroot

/-- Homogeneous L2 norm stability estimate (zero source difference). -/
theorem shifted_acoustic_norm_le_of_zero_forcing
    {a b c Λ K B L J : ℝ} {w v r : ℝ → H} {d : Letter → ℝ → H}
    {A A' : ℝ → H →L[ℝ] H} {S S' : Letter → ℝ → H →L[ℝ] H}
    (hs : a ≤ b) (hc : 0 < c) (hΛ : 0 ≤ Λ) (hK : 0 ≤ K) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hw : ContinuousOn w (Icc a b)) (hA : ContinuousOn A (Icc a b))
    (hwd : ∀ t ∈ Ioo a b, HasDerivAt w (v t) t)
    (hAd : ∀ t ∈ Ioo a b, HasDerivAt A (A' t) t)
    (hcoer : ∀ t ∈ Icc a b, ∀ z, c * ‖z‖ ^ 2 ≤ inner ℝ z (A t z))
    (hAup : ∀ t ∈ Icc a b, ‖A t‖ ≤ Λ)
    (hAs : ∀ t ∈ Ioo a b, (A t : H →ₗ[ℝ] H).IsSymmetric)
    (hSs : ∀ t ∈ Ioo a b, ∀ j, (S j t : H →ₗ[ℝ] H).IsSymmetric)
    (hSd : ∀ t ∈ Ioo a b, ∀ j, HasShiftedCoefficientDeriv J j (S j t) (S' j t))
    (hwdx : ∀ t ∈ Ioo a b, ∀ j, HasShiftedAcousticTangentialDeriv J j (w t) (d j t))
    (heq : ∀ t ∈ Ioo a b, A t (v t) + ∑ j, S j t (d j t) = r t)
    (hAb : ∀ t ∈ Ioo a b, ‖A' t‖ ≤ K)
    (hSb : ∀ t ∈ Ioo a b, ∀ j, ‖S' j t‖ ≤ B)
    (hr : ∀ t ∈ Ioo a b, ‖r t‖ ≤ L * ‖w t‖) :
    let M := (K + 5 * B + 2 * L) / c
    ∀ t ∈ Icc a b,
      ‖w t‖ ≤ Real.sqrt (Λ / c) * Real.exp ((M / 2) * (t - a)) * ‖w a‖ := by
  intro M t ht
  let e (s : ℝ) := inner ℝ (w s) (A s (w s))
  have he : ContinuousOn e (Icc a b) := hw.inner (hA.clm_apply hw)
  have hM : 0 ≤ M := by
    dsimp only [M]
    positivity
  have hrate (s : ℝ) (hs' : s ∈ Ioo a b) :
      HasDerivAt e (deriv e s) s ∧ deriv e s ≤ M * e s := by
    let k := inner ℝ (w s) (A' s (w s)) + ∑ j, inner ℝ (w s) (S' j s (w s)) +
      2 * inner ℝ (w s) (r s)
    have hk : HasDerivAt e k s := by
      have hcancel (j : Letter) : 2 * inner ℝ (w s) (S j s (d j s)) =
          -inner ℝ (w s) (S' j s (w s)) := by
        have hh := (hwdx s hs' j).inner_eq_neg (shifted_coeff_mul_deriv (hSd s hs' j) (hwdx s hs' j))
        have hsymm : inner ℝ (d j s) (S j s (w s)) = inner ℝ (w s) (S j s (d j s)) :=
          ((hSs s hs' j).apply_clm _ _).symm.trans (real_inner_comm _ _)
        rw [hsymm, inner_add_right] at hh
        linarith
      have hpair := congrArg (fun z : H => inner ℝ (w s) z) (heq s hs')
      simp only [inner_add_right, inner_sum] at hpair
      have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset Letter)) rfl (fun j _ => hcancel j)
      rw [← Finset.mul_sum, Finset.sum_neg_distrib] at hsum
      have henergy := hasDerivWithinAt_symmetric_energy (hwd s hs').hasDerivWithinAt
        (s := Set.univ) (hAd s hs').hasDerivWithinAt (hAs s hs')
      apply hasDerivWithinAt_univ.mp
      convert henergy using 1
      rw [real_inner_comm (A s (w s)) (v s), (hAs s hs').apply_clm (w s) (v s)]
      simp only [k]
      linarith
    rw [hk.deriv]
    refine ⟨hk, ?_⟩
    have hcoef (F : H →L[ℝ] H) (N : ℝ) (hN : ‖F‖ ≤ N) :
        inner ℝ (w s) (F (w s)) ≤ N * ‖w s‖ ^ 2 :=
      (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (F.le_of_opNorm_le hN _) (norm_nonneg _)).trans_eq (by ring)))
    have hdiv : ∑ j, inner ℝ (w s) (S' j s (w s)) ≤ 5 * B * ‖w s‖ ^ 2 := by
      calc
        _ ≤ ∑ _ : Letter, B * ‖w s‖ ^ 2 :=
          Finset.sum_le_sum fun j _ => hcoef _ _ (hSb s hs' j)
        _ = _ := by simp [mul_assoc]
    have hrpair : inner ℝ (w s) (r s) ≤ L * ‖w s‖ ^ 2 :=
      (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (hr s hs') (norm_nonneg _)).trans_eq (by ring)))
    have hmul := mul_le_mul_of_nonneg_left (hcoer s (Ioo_subset_Icc_self hs') (w s)) hM
    change M * (c * ‖w s‖ ^ 2) ≤ M * e s at hmul
    rw [← mul_assoc, show M * c = K + 5 * B + 2 * L from div_mul_cancel₀ _ hc.ne'] at hmul
    dsimp only [k]
    nlinarith only [hcoef _ _ (hAb s hs'), hdiv, hrpair, hmul]
  let f (s : ℝ) := Real.exp (-M * (s - a)) * e s
  have hf : ContinuousOn f (Icc a b) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.mul he
  have hfd (s : ℝ) (hs' : s ∈ Ioo a b) :
      HasDerivAt f (Real.exp (-M * (s - a)) * (deriv e s - M * e s)) s := by
    have h := (((hasDerivAt_id s).sub_const a).const_mul (-M)).exp.fun_mul (hrate s hs').1
    simp only [id_eq, mul_one] at h
    apply h.congr_deriv
    ring
  have hanti : AntitoneOn f (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hf
    · rw [interior_Icc]
      exact fun s hs' => (hfd s hs').differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs'
      rw [(hfd s hs').deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (sub_nonpos.mpr (hrate s hs').2)
  have hft : f t ≤ f a := hanti (left_mem_Icc.mpr hs) ht ht.1
  have het : e t ≤ Real.exp (M * (t - a)) * e a := by
    have h1 := mul_le_mul_of_nonneg_left hft (Real.exp_nonneg (M * (t - a)))
    dsimp only [f] at h1
    simp only [sub_self, mul_zero, Real.exp_zero, one_mul] at h1
    rwa [← mul_assoc, ← Real.exp_add, show M * (t - a) + -M * (t - a) = 0 by ring,
      Real.exp_zero, one_mul] at h1
  have hea : e a ≤ Λ * ‖w a‖ ^ 2 :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left ((A a).le_of_opNorm_le (hAup a (left_mem_Icc.mpr hs)) _)
        (norm_nonneg _)).trans_eq (by ring)))
  have hsq : ‖w t‖ ^ 2 ≤ (Λ / c) * Real.exp (M * (t - a)) * ‖w a‖ ^ 2 := by
    have h1 : c * ‖w t‖ ^ 2 ≤ Real.exp (M * (t - a)) * (Λ * ‖w a‖ ^ 2) :=
      (hcoer t ht (w t)).trans (het.trans (mul_le_mul_of_nonneg_left hea (Real.exp_nonneg _)))
    have h2 := div_le_div_of_nonneg_right h1 hc.le
    rw [mul_div_cancel_left₀ _ hc.ne'] at h2
    calc
      ‖w t‖ ^ 2 ≤ Real.exp (M * (t - a)) * (Λ * ‖w a‖ ^ 2) / c := h2
      _ = _ := by ring
  have hroot := (Real.sqrt_sq (norm_nonneg (w t))).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hexp_sq : Real.sqrt (Real.exp (M * (t - a))) = Real.exp ((M / 2) * (t - a)) := by
    rw [show M * (t - a) = ((M / 2) * (t - a)) * 2 by ring, Real.exp_mul,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.sqrt_sq (Real.exp_nonneg _)]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    hexp_sq, Real.sqrt_sq (norm_nonneg _)] at hroot
  exact hroot

private theorem actual_pointwise_equation_difference_with_source
    {C : FiniteAcousticSectionCoefficients} (Ω : ℝ × ℝ) {u ut vt f h : C(X, Vec)}
    {ux vx : Letter → C(X, Vec)}
    (hu : ∀ x, Matrix.of (C.1 x) *ᵥ ut x +
      ∑ j, Matrix.of (finiteAcousticGeneratorFlux Ω C.2.1 j x) *ᵥ ux j x =
        Matrix.of (C.2.2.1 x) *ᵥ u x + C.2.2.2 x + f x) :
    let r := act C.2.2.1 u + C.2.2.2 + h -
      (act C.1 vt + ∑ j, act (finiteAcousticGeneratorFlux Ω C.2.1 j) (vx j))
    mult C.1 (lift (ut - vt)) +
      (∑ j, mult (finiteAcousticGeneratorFlux Ω C.2.1 j) (lift (ux j - vx j))) =
        lift r + lift (f - h) := by
  intro r
  have he :
      act C.1 ut + ∑ j, act (finiteAcousticGeneratorFlux Ω C.2.1 j) (ux j) =
        act C.2.2.1 u + C.2.2.2 + f := by
    ext x i
    exact congrFun (hu x) i
  have hel := congrArg (fun q : C(X, Vec) => lift q) he
  simp only [map_add, map_sum, shiftedAcousticArrayToL2_continuousMatrixAction,
    finiteAcousticSectionMultiplier] at hel
  simp only [r, map_add, map_sub, map_sum, shiftedAcousticArrayToL2_continuousMatrixAction,
    finiteAcousticSectionMultiplier, Finset.sum_sub_distrib]
  have hrearr :
      mult C.1 (lift ut) - mult C.1 (lift vt) +
        (∑ x, mult (finiteAcousticGeneratorFlux Ω C.2.1 x) (lift (ux x)) -
          ∑ x, mult (finiteAcousticGeneratorFlux Ω C.2.1 x) (lift (vx x))) =
      (mult C.1 (lift ut) +
          ∑ x, mult (finiteAcousticGeneratorFlux Ω C.2.1 x) (lift (ux x))) -
        (mult C.1 (lift vt) +
          ∑ x, mult (finiteAcousticGeneratorFlux Ω C.2.1 x) (lift (vx x))) := by
    abel
  rw [hrearr, hel]
  abel

private theorem residual_diff_bound {a b : ℝ}
    {F : FiniteAcousticPoint → GeneratorCoefficients} (hF : ContDiff ℝ 1 F)
    {B : ℝ → C(X, FiniteAcousticBackground)}
    {u v r vt : ℝ → C(X, Vec)} {vx : Letter → ℝ → C(X, Vec)}
    (hB : ContinuousOn B (Icc a b)) (hu : ContinuousOn u (Icc a b))
    (hv : ContinuousOn v (Icc a b)) (hvt : ContinuousOn vt (Icc a b))
    (hvx : ∀ j, ContinuousOn (vx j) (Icc a b))
    (hr : ∀ t ∈ Icc a b, ∀ x,
      r t x = point_residual F ((B t x, u t x), vt t x, fun j => vx j t x) -
        point_residual F ((B t x, v t x), vt t x, fun j => vx j t x)) :
    ∃ L : ℝ, ∀ t ∈ Icc a b, ‖lift (r t)‖ ≤ L * ‖lift (u t - v t)‖ := by
  let p (w : ℝ → C(X, Vec)) (y : Icc a b × X) :
      FiniteAcousticPoint × (Vec × (Letter → Vec)) :=
    ((B y.1 y.2, w y.1 y.2), vt y.1 y.2, fun j => vx j y.1 y.2)
  have hp (w : ℝ → C(X, Vec)) (hw : ContinuousOn w (Icc a b)) : Continuous (p w) :=
    ((continuous_section_eval hB).prodMk (continuous_section_eval hw)).prodMk
      ((continuous_section_eval hvt).prodMk (continuous_pi fun j => continuous_section_eval (hvx j)))
  let K := range (p u) ∪ range (p v)
  have hK : IsCompact K := (isCompact_range (hp u hu)).union (isCompact_range (hp v hv))
  have hloc : LocallyLipschitzOn K (point_residual F) := by
    intro q _hq
    obtain ⟨L, s, hs, hl⟩ := (contDiff_point_residual hF).contDiffAt
      (x := q) |>.exists_lipschitzOnWith
    exact ⟨L, s, mem_nhdsWithin_of_mem_nhds hs, hl⟩
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact hK
  refine ⟨6 * (6 * (L : ℝ)), fun t ht => norm_lift_le_of_pointwise L.coe_nonneg fun x => by
    let y : Icc a b × X := (⟨t, ht⟩, x)
    have hl := hL.dist_le_mul (x := p u y) (y := p v y)
      (Or.inl (mem_range_self y)) (Or.inr (mem_range_self y))
    rw [dist_eq_norm, Prod.dist_eq, Prod.dist_eq, dist_self, dist_self,
      max_eq_right dist_nonneg, max_eq_left dist_nonneg, dist_eq_norm] at hl
    change ‖point_residual F ((B t x, u t x), vt t x, fun j => vx j t x) -
      point_residual F ((B t x, v t x), vt t x, fun j => vx j t x)‖ ≤
      (L : ℝ) * ‖u t x - v t x‖ at hl
    rw [← hr t ht x] at hl
    exact hl⟩

/-- **Outer continuation, dependence on parameters with source difference.**
For two admissible pointwise finite acoustic solutions on `[a, b]` with the
same background `B` whose equations differ by sources `f, h` with
`‖lift (f t - h t)‖ ≤ η`, the L2 difference satisfies
`‖lift (u t - v t)‖ ≤ C₀ * exp (K * (t - a)) * ‖lift (u a - v a)‖ + C * η`. -/
theorem finite_acoustic_nonlinear_l2_stability_with_source
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ) (Ω : ℝ × ℝ)
    {a b J c η : ℝ} (hab : a ≤ b) (hc : 0 < c) (hη : 0 ≤ η)
    {B : ℝ → C(X, FiniteAcousticBackground)} (hB : ContDiff ℝ 1 B)
    {Bx : Letter → ℝ → C(X, FiniteAcousticBackground)}
    (hBxc : ∀ j, ContinuousOn (Bx j) (Icc a b))
    (hBx : ∀ t ∈ Icc a b, ∀ j, HasDerivAt (fun s => (B t).comp (flow J j s)) (Bx j t) 0)
    {u v ut vt f h : ℝ → C(X, Vec)} {ux vx : Letter → ℝ → C(X, Vec)}
    (hutc : ContinuousOn ut (Icc a b)) (hvtc : ContinuousOn vt (Icc a b))
    (huxc : ∀ j, ContinuousOn (ux j) (Icc a b))
    (hvxc : ∀ j, ContinuousOn (vx j) (Icc a b))
    (hut : ∀ t ∈ Icc a b, HasDerivWithinAt u (ut t) (Icc a b) t)
    (hvt : ∀ t ∈ Icc a b, HasDerivWithinAt v (vt t) (Icc a b) t)
    (hux : ∀ t ∈ Icc a b, ∀ j, HasDerivAt (fun s => (u t).comp (flow J j s)) (ux j t) 0)
    (hvx : ∀ t ∈ Icc a b, ∀ j, HasDerivAt (fun s => (v t).comp (flow J j s)) (vx j t) 0)
    (hpu : ∀ t ∈ Icc a b, ∀ x, (B t x, u t x) ∈ finiteAcousticPointDomain mode ε α ℓ γ)
    (hpv : ∀ t ∈ Icc a b, ∀ x, (B t x, v t x) ∈ finiteAcousticPointDomain mode ε α ℓ γ)
    (hm : ∀ t ∈ Icc a b, ∀ x z,
      let C := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (u t))
      c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of (C.1 x) *ᵥ z))
    (heu : ∀ t ∈ Icc a b, ∀ x,
      let C := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (u t))
      Matrix.of (C.1 x) *ᵥ ut t x +
        (∑ j, Matrix.of (C.2.1 j x) *ᵥ finiteAcousticClockDirections Ω (fun i => ux i t x) j) =
          Matrix.of (C.2.2.1 x) *ᵥ u t x + C.2.2.2 x + f t x)
    (hev : ∀ t ∈ Icc a b, ∀ x,
      let C := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (v t))
      Matrix.of (C.1 x) *ᵥ vt t x +
        (∑ j, Matrix.of (C.2.1 j x) *ᵥ finiteAcousticClockDirections Ω (fun i => vx i t x) j) =
          Matrix.of (C.2.2.1 x) *ᵥ v t x + C.2.2.2 x + h t x)
    (hsrc : ∀ t ∈ Icc a b, ‖lift (f t - h t)‖ ≤ η) :
    ∃ K C₀ C : ℝ, 0 ≤ K ∧ 0 ≤ C₀ ∧ 0 ≤ C ∧
      ∀ t ∈ Icc a b,
        ‖lift (u t - v t)‖ ≤
          C₀ * Real.exp (K * (t - a)) * ‖lift (u a - v a)‖ + C * η := by
  let I := Icc a b
  let P (w : ℝ → C(X, Vec)) (t : ℝ) := (B t).prodMk (w t)
  let C (w : ℝ → C(X, Vec)) (t : ℝ) :=
    finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ (P w t)
  have hu : ContinuousOn u I := fun t ht => (hut t ht).continuousWithinAt
  have hv : ContinuousOn v I := fun t ht => (hvt t ht).continuousWithinAt
  have hPc (w : ℝ → C(X, Vec)) (hw : ContinuousOn w I) : ContinuousOn (P w) I :=
    section_pair_continuousOn hB.continuous.continuousOn hw
  obtain ⟨F₀, hF₀, hFu₀, hFv₀⟩ := extend_actual_coefficients mode hε α ℓ δ γ
    (hPc u hu) (hPc v hv) hpu hpv
  let F := expandAcousticPointCoefficients Ω ∘ F₀
  have hF : ContDiff ℝ 1 F := (contDiff_expandAcousticPointCoefficients Ω).comp hF₀
  have hFu (t : ℝ) (ht : t ∈ I) (x : X) :
      F (P u t x) = ((C u t).1 x, fun j => finiteAcousticGeneratorFlux Ω (C u t).2.1 j x,
        (C u t).2.2.1 x, (C u t).2.2.2 x) := by
    change expandAcousticPointCoefficients Ω (F₀ (P u t x)) = _
    rw [hFu₀ t ht x]
    exact expandAcousticPointCoefficients_readback Ω (C u t) x
  have hFv (t : ℝ) (ht : t ∈ I) (x : X) :
      F (P v t x) = ((C v t).1 x, fun j => finiteAcousticGeneratorFlux Ω (C v t).2.1 j x,
        (C v t).2.2.1 x, (C v t).2.2.2 x) := by
    change expandAcousticPointCoefficients Ω (F₀ (P v t x)) = _
    rw [hFv₀ t ht x]
    exact expandAcousticPointCoefficients_readback Ω (C v t) x
  let pt (t : ℝ) := (deriv B t).prodMk (ut t)
  let px (j : Letter) (t : ℝ) := (Bx j t).prodMk (ux j t)
  have hpt (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt (P u) (pt t) t :=
    section_pair_derivative (hB.differentiable one_ne_zero t).hasDerivAt
      ((hut t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have hpx (t : ℝ) (ht : t ∈ I) (j : Letter) :
      HasDerivAt (fun s => (P u t).comp (flow J j s)) (px j t) 0 :=
    section_pair_derivative (hBx t ht j) (hux t ht j)
  obtain ⟨A, A', S, S', M₀, N₀, hA, hS, hAc, hAd, hSd, hM₀, hN₀, hAb, hSb₀⟩ :=
    coefficient_operators hF (hPc u hu) hpt hpx
      (section_pair_continuousOn (hB.continuous_deriv le_rfl).continuousOn hutc)
      (fun j => section_pair_continuousOn (hBxc j) (huxc j))
      (fun t ht x => congrArg Prod.fst (hFu t ht x))
      (fun t ht j x => congrArg (fun z : GeneratorCoefficients => z.2.1 j) (hFu t ht x))
  obtain ⟨Λ, hΛ, hAup⟩ := continuousOn_norm_bounded hAc
  let r (t : ℝ) := act (C u t).2.2.1 (u t) + (C u t).2.2.2 + h t -
    (act (C u t).1 (vt t) + ∑ j, act (finiteAcousticGeneratorFlux Ω (C u t).2.1 j) (vx j t))
  have hru (t : ℝ) (ht : t ∈ I) (x : X) :
      r t x = point_residual F ((B t x, u t x), vt t x, fun j => vx j t x) -
        point_residual F ((B t x, v t x), vt t x, fun j => vx j t x) := by
    have hrv : point_residual F ((B t x, v t x), vt t x, fun j => vx j t x) = -h t x := by
      unfold point_residual
      rw [show (B t x, v t x) = P v t x from rfl, hFv t ht x]
      have hh := hev t ht x
      dsimp only at hh
      rw [sum_physicalFlux_eq_generator Ω _ (fun i => vx i t x) x] at hh
      dsimp only [C, P]
      rw [show ((B t).prodMk (v t) x).2 = v t x from rfl, hh]
      abel
    rw [hrv, sub_neg_eq_add]
    unfold point_residual
    rw [show (B t x, u t x) = P u t x from rfl, hFu t ht x]
    dsimp only [C, P]
    rw [show ((B t).prodMk (u t) x).2 = u t x from rfl]
    simp only [r, sub_apply, add_apply, sum_apply,
      acousticContinuousMatrixAction, ContinuousMap.coe_mk]
    abel
  obtain ⟨L, hL⟩ := residual_diff_bound hF hB.continuous.continuousOn hu hv
    hvtc (fun j => hvxc j) hru
  let L₀ := max L 0
  have hcoer (t : ℝ) (ht : t ∈ I) (z : H) : c * ‖z‖ ^ 2 ≤ inner ℝ z (A t z) := by
    rw [hA t ht]
    apply finiteAcousticSectionCoefficientsOfPoint_coercive mode hε α ℓ δ γ (P u t) (hpu t ht)
    intro x y
    rw [← congrArg Prod.fst (finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ
      (P u t) (hpu t ht) x)]
    exact hm t ht x y
  have hsym (t : ℝ) (ht : t ∈ I) :
      (A t : H →ₗ[ℝ] H).IsSymmetric ∧ ∀ j, (S j t : H →ₗ[ℝ] H).IsSymmetric := by
    have hh := actual_section_symmetry mode hε α ℓ δ γ Ω (P u t) (hpu t ht)
    exact ⟨(hA t ht).symm ▸ hh.1, fun j => (hS t ht j).symm ▸ hh.2 j⟩
  let w (t : ℝ) := lift (u t - v t)
  have hw : ContinuousOn w I := shiftedAcousticArrayToL2.continuous.comp_continuousOn (hu.sub hv)
  have hwd (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt w (lift (ut t - vt t)) t :=
    shiftedAcousticArrayToL2.hasFDerivAt.comp_hasDerivAt t
      (((hut t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).sub
        ((hvt t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)))
  have hwdx (t : ℝ) (ht : t ∈ I) (j : Letter) :
      HasShiftedAcousticTangentialDeriv J j (w t) (lift (ux j t - vx j t)) := by
    apply strong_flow_derivative
    exact (hux t ht j).sub (hvx t ht j)
  have he (t : ℝ) (ht : t ∈ I) :
      A t (lift (ut t - vt t)) + (∑ j, S j t (lift (ux j t - vx j t))) =
        lift (r t) + lift (f t - h t) := by
    simp only [hA t ht, hS t ht]
    apply actual_pointwise_equation_difference_with_source (C := C u t) Ω
    intro x
    have hh := heu t ht x
    dsimp only at hh
    rw [sum_physicalFlux_eq_generator Ω _ (fun i => ux i t x) x] at hh
    exact hh
  let M := (M₀ + 5 * N₀ + 2 * L₀ + 1) / c
  refine ⟨M / 2, Real.sqrt (Λ / c), Real.sqrt ((b - a) / c) * Real.exp ((M / 2) * (b - a)),
    by positivity, by positivity, by positivity, ?_⟩
  intro t ht
  exact shifted_acoustic_norm_le_of_forcing hab hc hΛ hM₀ hN₀ (le_max_right L 0) hη
    hw hAc hwd hAd hcoer hAup
    (fun s hs => (hsym s (Ioo_subset_Icc_self hs)).1)
    (fun s hs => (hsym s (Ioo_subset_Icc_self hs)).2)
    (fun s hs => hSd s (Ioo_subset_Icc_self hs))
    (fun s hs => hwdx s (Ioo_subset_Icc_self hs))
    (fun s hs => he s (Ioo_subset_Icc_self hs))
    (fun s hs => hAb s (Ioo_subset_Icc_self hs))
    (fun s hs => hSb₀ s (Ioo_subset_Icc_self hs))
    (fun s hs => (hL s (Ioo_subset_Icc_self hs)).trans
      (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _)))
    (fun s hs => hsrc s (Ioo_subset_Icc_self hs))
    t ht

/-- **Outer continuation, dependence on initial data (zero source difference).**
For two admissible pointwise finite acoustic solutions on `[a, b]` with the
same background `B`, there exist nonnegative constants `K, C₀` (depending on
the compact range and first-order bounds) such that
`‖lift (u t - v t)‖ ≤ C₀ * exp (K * (t - a)) * ‖lift (u a - v a)‖`. -/
theorem finite_acoustic_nonlinear_l2_stability
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ) (Ω : ℝ × ℝ)
    {a b J c : ℝ} (hab : a ≤ b) (hc : 0 < c)
    {B : ℝ → C(X, FiniteAcousticBackground)} (hB : ContDiff ℝ 1 B)
    {Bx : Letter → ℝ → C(X, FiniteAcousticBackground)}
    (hBxc : ∀ j, ContinuousOn (Bx j) (Icc a b))
    (hBx : ∀ t ∈ Icc a b, ∀ j, HasDerivAt (fun s => (B t).comp (flow J j s)) (Bx j t) 0)
    {u v ut vt : ℝ → C(X, Vec)} {ux vx : Letter → ℝ → C(X, Vec)}
    (hutc : ContinuousOn ut (Icc a b)) (hvtc : ContinuousOn vt (Icc a b))
    (huxc : ∀ j, ContinuousOn (ux j) (Icc a b))
    (hvxc : ∀ j, ContinuousOn (vx j) (Icc a b))
    (hut : ∀ t ∈ Icc a b, HasDerivWithinAt u (ut t) (Icc a b) t)
    (hvt : ∀ t ∈ Icc a b, HasDerivWithinAt v (vt t) (Icc a b) t)
    (hux : ∀ t ∈ Icc a b, ∀ j, HasDerivAt (fun s => (u t).comp (flow J j s)) (ux j t) 0)
    (hvx : ∀ t ∈ Icc a b, ∀ j, HasDerivAt (fun s => (v t).comp (flow J j s)) (vx j t) 0)
    (hpu : ∀ t ∈ Icc a b, ∀ x, (B t x, u t x) ∈ finiteAcousticPointDomain mode ε α ℓ γ)
    (hpv : ∀ t ∈ Icc a b, ∀ x, (B t x, v t x) ∈ finiteAcousticPointDomain mode ε α ℓ γ)
    (hm : ∀ t ∈ Icc a b, ∀ x z,
      let C := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (u t))
      c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of (C.1 x) *ᵥ z))
    (heu : ∀ t ∈ Icc a b, ∀ x,
      let C := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (u t))
      Matrix.of (C.1 x) *ᵥ ut t x +
        (∑ j, Matrix.of (C.2.1 j x) *ᵥ finiteAcousticClockDirections Ω (fun i => ux i t x) j) =
          Matrix.of (C.2.2.1 x) *ᵥ u t x + C.2.2.2 x)
    (hev : ∀ t ∈ Icc a b, ∀ x,
      let C := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (v t))
      Matrix.of (C.1 x) *ᵥ vt t x +
        (∑ j, Matrix.of (C.2.1 j x) *ᵥ finiteAcousticClockDirections Ω (fun i => vx i t x) j) =
          Matrix.of (C.2.2.1 x) *ᵥ v t x + C.2.2.2 x) :
    ∃ K C₀ : ℝ, 0 ≤ K ∧ 0 ≤ C₀ ∧
      ∀ t ∈ Icc a b,
        ‖lift (u t - v t)‖ ≤ C₀ * Real.exp (K * (t - a)) * ‖lift (u a - v a)‖ := by
  let I := Icc a b
  let P (w : ℝ → C(X, Vec)) (t : ℝ) := (B t).prodMk (w t)
  let C (w : ℝ → C(X, Vec)) (t : ℝ) :=
    finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ (P w t)
  have hu : ContinuousOn u I := fun t ht => (hut t ht).continuousWithinAt
  have hv : ContinuousOn v I := fun t ht => (hvt t ht).continuousWithinAt
  have hPc (w : ℝ → C(X, Vec)) (hw : ContinuousOn w I) : ContinuousOn (P w) I :=
    section_pair_continuousOn hB.continuous.continuousOn hw
  obtain ⟨F₀, hF₀, hFu₀, hFv₀⟩ := extend_actual_coefficients mode hε α ℓ δ γ
    (hPc u hu) (hPc v hv) hpu hpv
  let F := expandAcousticPointCoefficients Ω ∘ F₀
  have hF : ContDiff ℝ 1 F := (contDiff_expandAcousticPointCoefficients Ω).comp hF₀
  have hFu (t : ℝ) (ht : t ∈ I) (x : X) :
      F (P u t x) = ((C u t).1 x, fun j => finiteAcousticGeneratorFlux Ω (C u t).2.1 j x,
        (C u t).2.2.1 x, (C u t).2.2.2 x) := by
    change expandAcousticPointCoefficients Ω (F₀ (P u t x)) = _
    rw [hFu₀ t ht x]
    exact expandAcousticPointCoefficients_readback Ω (C u t) x
  have hFv (t : ℝ) (ht : t ∈ I) (x : X) :
      F (P v t x) = ((C v t).1 x, fun j => finiteAcousticGeneratorFlux Ω (C v t).2.1 j x,
        (C v t).2.2.1 x, (C v t).2.2.2 x) := by
    change expandAcousticPointCoefficients Ω (F₀ (P v t x)) = _
    rw [hFv₀ t ht x]
    exact expandAcousticPointCoefficients_readback Ω (C v t) x
  let pt (t : ℝ) := (deriv B t).prodMk (ut t)
  let px (j : Letter) (t : ℝ) := (Bx j t).prodMk (ux j t)
  have hpt (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt (P u) (pt t) t :=
    section_pair_derivative (hB.differentiable one_ne_zero t).hasDerivAt
      ((hut t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have hpx (t : ℝ) (ht : t ∈ I) (j : Letter) :
      HasDerivAt (fun s => (P u t).comp (flow J j s)) (px j t) 0 :=
    section_pair_derivative (hBx t ht j) (hux t ht j)
  obtain ⟨A, A', S, S', M₀, N₀, hA, hS, hAc, hAd, hSd, hM₀, hN₀, hAb, hSb₀⟩ :=
    coefficient_operators hF (hPc u hu) hpt hpx
      (section_pair_continuousOn (hB.continuous_deriv le_rfl).continuousOn hutc)
      (fun j => section_pair_continuousOn (hBxc j) (huxc j))
      (fun t ht x => congrArg Prod.fst (hFu t ht x))
      (fun t ht j x => congrArg (fun z : GeneratorCoefficients => z.2.1 j) (hFu t ht x))
  obtain ⟨Λ, hΛ, hAup⟩ := continuousOn_norm_bounded hAc
  let r (t : ℝ) := act (C u t).2.2.1 (u t) + (C u t).2.2.2 -
    (act (C u t).1 (vt t) + ∑ j, act (finiteAcousticGeneratorFlux Ω (C u t).2.1 j) (vx j t))
  have hru (t : ℝ) (ht : t ∈ I) (x : X) :
      r t x = point_residual F ((B t x, u t x), vt t x, fun j => vx j t x) := by
    unfold point_residual
    rw [show (B t x, u t x) = P u t x from rfl, hFu t ht x]
    simp only [r, sub_apply, add_apply, sum_apply,
      acousticContinuousMatrixAction, ContinuousMap.coe_mk]
    rfl
  have hrv (t : ℝ) (ht : t ∈ I) (x : X) :
      point_residual F ((B t x, v t x), vt t x, fun j => vx j t x) = 0 := by
    unfold point_residual
    rw [show (B t x, v t x) = P v t x from rfl, hFv t ht x]
    have hh := hev t ht x
    dsimp only at hh
    rw [sum_physicalFlux_eq_generator Ω _ (fun i => vx i t x) x] at hh
    exact sub_eq_zero.mpr hh.symm
  obtain ⟨L, hL⟩ := residual_bound hF hB.continuous.continuousOn hu hv
    hvtc (fun j => hvxc j) hru hrv
  let L₀ := max L 0
  have hcoer (t : ℝ) (ht : t ∈ I) (z : H) : c * ‖z‖ ^ 2 ≤ inner ℝ z (A t z) := by
    rw [hA t ht]
    apply finiteAcousticSectionCoefficientsOfPoint_coercive mode hε α ℓ δ γ (P u t) (hpu t ht)
    intro x y
    rw [← congrArg Prod.fst (finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ
      (P u t) (hpu t ht) x)]
    exact hm t ht x y
  have hsym (t : ℝ) (ht : t ∈ I) :
      (A t : H →ₗ[ℝ] H).IsSymmetric ∧ ∀ j, (S j t : H →ₗ[ℝ] H).IsSymmetric := by
    have hh := actual_section_symmetry mode hε α ℓ δ γ Ω (P u t) (hpu t ht)
    exact ⟨(hA t ht).symm ▸ hh.1, fun j => (hS t ht j).symm ▸ hh.2 j⟩
  let w (t : ℝ) := lift (u t - v t)
  have hw : ContinuousOn w I := shiftedAcousticArrayToL2.continuous.comp_continuousOn (hu.sub hv)
  have hwd (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt w (lift (ut t - vt t)) t :=
    shiftedAcousticArrayToL2.hasFDerivAt.comp_hasDerivAt t
      (((hut t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).sub
        ((hvt t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)))
  have hwdx (t : ℝ) (ht : t ∈ I) (j : Letter) :
      HasShiftedAcousticTangentialDeriv J j (w t) (lift (ux j t - vx j t)) := by
    apply strong_flow_derivative
    exact (hux t ht j).sub (hvx t ht j)
  have he (t : ℝ) (ht : t ∈ I) :
      A t (lift (ut t - vt t)) + (∑ j, S j t (lift (ux j t - vx j t))) =
        lift (r t) := by
    simp only [hA t ht, hS t ht]
    apply actual_pointwise_equation_difference (C := C u t) Ω
    intro x
    have hh := heu t ht x
    dsimp only at hh
    rw [sum_physicalFlux_eq_generator Ω _ (fun i => ux i t x) x] at hh
    exact hh
  let M := (M₀ + 5 * N₀ + 2 * L₀) / c
  refine ⟨M / 2, Real.sqrt (Λ / c), by positivity, by positivity, ?_⟩
  intro t ht
  exact shifted_acoustic_norm_le_of_zero_forcing hab hc hΛ hM₀ hN₀ (le_max_right L 0)
    hw hAc hwd hAd hcoer hAup
    (fun s hs => (hsym s (Ioo_subset_Icc_self hs)).1)
    (fun s hs => (hsym s (Ioo_subset_Icc_self hs)).2)
    (fun s hs => hSd s (Ioo_subset_Icc_self hs))
    (fun s hs => hwdx s (Ioo_subset_Icc_self hs))
    (fun s hs => he s (Ioo_subset_Icc_self hs))
    (fun s hs => hAb s (Ioo_subset_Icc_self hs))
    (fun s hs => hSb₀ s (Ioo_subset_Icc_self hs))
    (fun s hs => (hL s (Ioo_subset_Icc_self hs)).trans
      (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _)))
    t ht

/-- **Outer continuation, L2 stability of two finite acoustic local evolutions.**
For two `FiniteAcousticLocalEvolution` solutions on the same interval `[a, b]`
with the same background `B`, the L2 norm of their difference grows at most
exponentially in `t - a`. -/
theorem FiniteAcousticLocalEvolution.l2_stability
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0}
    {α ℓ δ γ J a b c : ℝ} {Ω : ℝ × ℝ} {k : ℕ} (hk : 1 ≤ k) (hab : a ≤ b) (hc : 0 < c)
    {B : ℝ → C(X, FiniteAcousticBackground)}
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (z : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), z) = F (t, (θ, z)))
    {gu gv : C(X, Vec)} {Gu Gv : List Letter → ℝ → C(X, Vec)} {Vu Vv : ℝ → C(X, Vec)}
    (hu : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k gu Gu Vu)
    (hv : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k gv Gv Vv) :
    ∃ K C₀ : ℝ, 0 ≤ K ∧ 0 ≤ C₀ ∧
      ∀ t ∈ Icc a b,
        ‖lift (Gu [] t - Gv [] t)‖ ≤
          C₀ * Real.exp (K * (t - a)) * ‖lift (Gu [] a - Gv [] a)‖ := by
  have hdu := hu
  have hdv := hv
  unfold FiniteAcousticLocalEvolution at hdu hdv
  have hnil : ([] : List Letter).length < k := hk
  have hBreg : ContDiff ℝ 1 B :=
    (finiteAcousticBackground_regular_of_ambient J B F hF hB).1.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  obtain ⟨Bx, hBxc, hBx⟩ := exists_finiteAcousticBackground_flow_words J B F hF hB
  exact finite_acoustic_nonlinear_l2_stability mode hε α ℓ δ γ Ω hab hc hBreg (Bx := Bx)
    (fun j => (hBxc j).continuousOn) (fun t _ j => hBx t j)
    hdu.2.1 hdv.2.1
    (fun j => hdu.2.2.1 [j] hk) (fun j => hdv.2.2.1 [j] hk)
    (fun t ht => (hdu.2.2.2.2 t ht).1) (fun t ht => (hdv.2.2.2.2 t ht).1)
    (fun t ht j => by
      simpa only [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] using
        hdu.2.2.2.1 t ht [] hnil j 0)
    (fun t ht j => by
      simpa only [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] using
        hdv.2.2.2.1 t ht [] hnil j 0)
    (fun t ht x => ((hdu.2.2.2.2 t ht).2 x).1)
    (fun t ht x => ((hdv.2.2.2.2 t ht).2 x).1)
    (fun t ht x => ((hdu.2.2.2.2 t ht).2 x).2.1)
    (fun t ht x => ((hdu.2.2.2.2 t ht).2 x).2.2)
    (fun t ht x => ((hdv.2.2.2.2 t ht).2 x).2.2)

end NLW

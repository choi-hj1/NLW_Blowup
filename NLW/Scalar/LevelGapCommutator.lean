module

public import NLW.Scalar.LevelGapEnergy
public import NLW.Scalar.WeylCommutator

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weyl cutoff insertion for the annular gap energy

The scalar Fourier commutator retains its two shift parameters. This makes it possible
to insert a cutoff at the incoming frequency and distinguish the terms with small
shifts from the terms that cross the enlarged annulus.
-/

public section

namespace NLW

open MeasureTheory
open scoped ENNReal

/-- The exact midpoint amplitude of the difference of the two ordered Weyl products,
with both products expressed in the same shift variables. -/
@[expose] noncomputable def weylPairCommutatorAmplitude
    (q f : Space → Space → ℂ) (p : Space × Space) (y : Space) : ℂ :=
  weylComposeAmplitude q f p.1 p.2 y - weylComposeAmplitude f q p.2 p.1 y

/-- The exact commutator is a single pair integral for bounded shift amplitudes
and bounded Fourier profiles. -/
theorem weyl_fourier_commutator_eq_pairIntegral
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {q f : Space → Space → ℂ} {u : Space → ℂ} {Q F U : ℝ}
    (hq : Measurable (Function.uncurry q)) (hf : Measurable (Function.uncurry f))
    (hu : Measurable u) (hQ : ∀ z y, ‖q z y‖ ≤ Q) (hF : ∀ z y, ‖f z y‖ ≤ F)
    (hU : ∀ y, ‖u y‖ ≤ U) (x : Space) :
    weylFourierOp μ q (weylFourierOp ν f u) x - weylFourierOp ν f (weylFourierOp μ q u) x =
      weylPairIntegral μ ν (weylPairCommutatorAmplitude q f) u x := by
  have hQ₀ := (norm_nonneg _).trans (hQ 0 0)
  have hF₀ := (norm_nonneg _).trans (hF 0 0)
  have intμ : Integrable (fun z : Space ↦ (1 + ‖z‖) ^ (0 : ℕ)) μ := by
    simp only [pow_zero, integrable_const]
  have intν : Integrable (fun z : Space ↦ (1 + ‖z‖) ^ (0 : ℕ)) ν := by
    simp only [pow_zero, integrable_const]
  have hQg (z y : Space) : ‖q z y‖ ≤ Q * (1 + ‖z‖ + ‖y‖) ^ (0 : ℕ) := by
    simpa only [pow_zero, mul_one] using hQ z y
  have hFg (z y : Space) : ‖f z y‖ ≤ F * (1 + ‖z‖ + ‖y‖) ^ (0 : ℕ) := by
    simpa only [pow_zero, mul_one] using hF z y
  have h₁ := integrable_weyl_compose_integrand hq hf hu hQ₀ hF₀ hQg hFg hU intμ intν x
  have h₂ := (integrable_weyl_compose_integrand hf hq hu hF₀ hQ₀ hFg hQg hU intν intμ x).swap
  rw [weyl_fourier_op_comp hq hf hu hQ₀ hF₀ hQg hFg hU intμ intν x,
    weyl_fourier_op_comp hf hq hu hF₀ hQ₀ hFg hQg hU intν intμ x, ← integral_prod_swap
      (fun s : Space × Space ↦ weylComposeAmplitude f q s.1 s.2
        (x - (1 / 2 : ℝ) • (s.1 + s.2)) * u (x - (s.1 + s.2)))]
  change Integrable (fun p : Space × Space ↦ weylComposeAmplitude f q p.swap.1 p.swap.2
    (x - (1 / 2 : ℝ) • (p.swap.1 + p.swap.2)) * u (x - (p.swap.1 + p.swap.2))) (μ.prod ν) at h₂
  rw [← integral_sub h₁ h₂]
  apply integral_congr_ae
  exact .of_forall fun p ↦ by
    simp only [Prod.fst_swap, Prod.snd_swap, add_comm p.2 p.1,
      weylPairCommutatorAmplitude, sub_mul]

/-- The leading amplitude is the Poisson term of the two Weyl products. The local
quadratic error is the difference of their two actual midpoint Taylor remainders. -/
theorem weyl_pair_commutator_amplitude_eq
    (q f : Space → Space → ℂ) (p : Space × Space) (y : Space) :
    weylPairCommutatorAmplitude q f p y =
      weylPairPoissonAmplitude q f p y / Complex.I +
        (weylPairRemainderAmplitude q f p y - weylPairRemainderAmplitude f q p.swap y) := by
  rw [← (weyl_pair_taylor_sub_swap q f p y).2]
  simp only [weylPairCommutatorAmplitude, weylPairRemainderAmplitude, Prod.fst_swap, Prod.snd_swap]
  ring

/-- Uniform value and semiclassically scaled frequency derivative bounds for a scalar
shift amplitude. Spatial regularity enters separately through moments of the shift measure. -/
structure SemiclassicalWeylBounds (H C : ℝ) (q : Space → Space → ℂ) where
  /-- The amplitude is jointly measurable. -/
  measurable : Measurable (Function.uncurry q)
  /-- The first partial derivative is jointly measurable. -/
  measurable_fderiv : Measurable (fun zy : Space × Space ↦ fderiv ℝ (q zy.1) zy.2)
  /-- Frequency sections have two continuous derivatives. -/
  contDiff : ∀ z, ContDiff ℝ 2 (q z)
  /-- Uniform zeroth order bound. -/
  norm_le : ∀ z y, ‖q z y‖ ≤ C
  /-- The first frequency derivative gains one semiclassical power. -/
  norm_fderiv_le : ∀ z y, ‖fderiv ℝ (q z) y‖ ≤ C * H
  /-- The second frequency derivative gains two semiclassical powers. -/
  norm_fderiv_fderiv_le : ∀ z y, ‖fderiv ℝ (fderiv ℝ (q z)) y‖ ≤ C * H ^ 2

private theorem norm_weyl_pair_remainder_amplitude_le_semiclassical
    {H Q F : ℝ} {q f : Space → Space → ℂ}
    (hq : SemiclassicalWeylBounds H Q q) (hf : SemiclassicalWeylBounds H F f)
    (p : Space × Space) (y : Space) :
    ‖weylPairRemainderAmplitude q f p y‖ ≤
      Q * F * H ^ 2 * (‖p.1‖ + ‖p.2‖) ^ 2 / 8 := by
  have h := norm_weyl_shift_remainder_le (hq.contDiff p.1) (hf.contDiff p.2) y p.1 p.2
    (fun t _ ↦ hq.norm_fderiv_le _ _) (fun t _ ↦ hq.norm_fderiv_fderiv_le _ _)
    (fun t _ ↦ hf.norm_fderiv_le _ _) (fun t _ ↦ hf.norm_fderiv_fderiv_le _ _)
  simp only [neg_smul, ← sub_eq_add_neg, weylPairRemainderAmplitude, weylComposeAmplitude,
    weylPairTaylorAmplitude, sub_add_eq_sub_sub] at h ⊢
  refine h.trans ?_
  have hQ := (norm_nonneg _).trans (hq.norm_le 0 0)
  have hF := (norm_nonneg _).trans (hf.norm_le 0 0)
  calc
    _ ≤ ((Q * H ^ 2) * ‖p.2‖ ^ 2 * F + Q * (F * H ^ 2) * ‖p.1‖ ^ 2) / 8 +
        Q * H * (F * H) * ‖p.2‖ * ‖p.1‖ / 4 := by
      gcongr
      · exact hf.norm_le _ _
      · exact hq.norm_le _ _
    _ = _ := by ring

/-- The actual commutator minus its Poisson term has two powers of the frequency scale,
with a quadratic moment of the two shifts. -/
theorem norm_weyl_pair_commutator_sub_poisson_le
    {H Q F : ℝ} {q f : Space → Space → ℂ}
    (hq : SemiclassicalWeylBounds H Q q) (hf : SemiclassicalWeylBounds H F f)
    (p : Space × Space) (y : Space) :
    ‖weylPairCommutatorAmplitude q f p y - weylPairPoissonAmplitude q f p y / Complex.I‖ ≤
      Q * F * H ^ 2 * (‖p.1‖ + ‖p.2‖) ^ 2 / 4 := by
  rw [weyl_pair_commutator_amplitude_eq, add_sub_cancel_left]
  refine (norm_sub_le _ _).trans ((add_le_add
    (norm_weyl_pair_remainder_amplitude_le_semiclassical hq hf p y)
    (norm_weyl_pair_remainder_amplitude_le_semiclassical hf hq p.swap y)).trans_eq ?_)
  simp only [Prod.fst_swap, Prod.snd_swap]
  ring

private theorem measurable_weyl_pair_poisson_div
    {H Q F : ℝ} {q f : Space → Space → ℂ}
    (hq : SemiclassicalWeylBounds H Q q) (hf : SemiclassicalWeylBounds H F f) :
    Measurable (Function.uncurry (fun p y ↦ weylPairPoissonAmplitude q f p y / Complex.I)) := by
  have h₁ : Measurable (fun z : (Space × Space) × Space ↦ (z.1.1, z.2)) := by fun_prop
  have h₂ : Measurable (fun z : (Space × Space) × Space ↦ (z.1.2, z.2)) := by fun_prop
  have happ : Measurable (fun a : (Space →L[ℝ] ℂ) × Space ↦ a.1 a.2) :=
    (continuous_fst.clm_apply continuous_snd).measurable
  have hq' := happ.comp ((hq.measurable_fderiv.comp h₁).prodMk
    (measurable_snd.comp measurable_fst))
  have hf' := happ.comp ((hf.measurable_fderiv.comp h₂).prodMk
    (measurable_fst.comp measurable_fst))
  exact ((hq'.mul (measurable_const.mul (hf.measurable.comp h₂))).sub
    ((measurable_const.mul (hq.measurable.comp h₁)).mul hf')).div_const _

private theorem measurable_weyl_pair_commutator_amplitude
    {q f : Space → Space → ℂ} (hq : Measurable (Function.uncurry q))
    (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (weylPairCommutatorAmplitude q f)) := by
  have hp (sign : ℝ) :
      Measurable (fun z : (Space × Space) × Space ↦ (z.1.1, z.2 + sign • z.1.2)) := by fun_prop
  have hp' (sign : ℝ) :
      Measurable (fun z : (Space × Space) × Space ↦ (z.1.2, z.2 + sign • z.1.1)) := by fun_prop
  have h := ((hq.comp (hp (1 / 2))).mul (hf.comp (hp' (-(1 / 2))))).sub
      ((hf.comp (hp' (1 / 2))).mul (hq.comp (hp (-(1 / 2)))))
  convert h using 1
  funext z
  simp only [Function.uncurry, weylPairCommutatorAmplitude, weylComposeAmplitude, Pi.sub_apply,
    Pi.mul_apply, Function.comp_apply, neg_smul, ← sub_eq_add_neg]

/-- The scaled Poisson amplitude has just one shift moment. -/
theorem norm_weyl_pair_poisson_div_le
    {H Q F : ℝ} {q f : Space → Space → ℂ}
    (hq : SemiclassicalWeylBounds H Q q) (hf : SemiclassicalWeylBounds H F f)
    (hH : 0 ≤ H) (p : Space × Space) (y : Space) :
    ‖weylPairPoissonAmplitude q f p y / Complex.I‖ ≤
      Q * F * H * (‖p.1‖ + ‖p.2‖) := by
  have hQ := (norm_nonneg _).trans (hq.norm_le 0 0)
  have hF := (norm_nonneg _).trans (hf.norm_le 0 0)
  rw [norm_div, Complex.norm_I, div_one, weylPairPoissonAmplitude]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_I, one_mul]
  calc
    _ ≤ (Q * H * ‖p.2‖) * F + Q * (F * H * ‖p.1‖) :=
      add_le_add
        (mul_le_mul ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hq.norm_fderiv_le _ _) (norm_nonneg _)))
          (hf.norm_le _ _) (norm_nonneg _) (by positivity))
        (mul_le_mul (hq.norm_le _ _) ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hf.norm_fderiv_le _ _) (norm_nonneg _)))
          (norm_nonneg _) hQ)
    _ = _ := by ring

/-- For a Fourier multiplier equal to one wherever the leading symbol can be nonzero,
cutoff insertion in the Poisson term gains a further power of the semiclassical scale.
The frequency argument of the multiplier is the incoming frequency. -/
theorem norm_weyl_pair_poisson_cutoff_insertion_le
    {H Q F L : ℝ} {q f : Space → Space → ℂ} {χ : Space → ℂ}
    (hq : SemiclassicalWeylBounds H Q q) (hf : SemiclassicalWeylBounds H F f)
    (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hχ : ∀ y y', ‖χ y - χ y'‖ ≤ L * H * ‖y - y'‖)
    (hplateau : ∀ p y, weylPairPoissonAmplitude q f p y ≠ 0 → χ y = 1)
    (p : Space × Space) (y : Space) :
    ‖(weylPairPoissonAmplitude q f p y / Complex.I) *
        (1 - χ (y - (1 / 2 : ℝ) • (p.1 + p.2)))‖ ≤
      Q * F * L * H ^ 2 * (‖p.1‖ + ‖p.2‖) ^ 2 / 2 := by
  have hQ := (norm_nonneg _).trans (hq.norm_le 0 0)
  have hF := (norm_nonneg _).trans (hf.norm_le 0 0)
  have hLH := mul_nonneg hL hH
  by_cases hz : weylPairPoissonAmplitude q f p y = 0
  · rw [hz, zero_div, zero_mul, norm_zero]
    positivity
  have hχ' : ‖1 - χ (y - (1 / 2 : ℝ) • (p.1 + p.2))‖ ≤
      L * H * ((1 / 2) * (‖p.1‖ + ‖p.2‖)) := by
    rw [← hplateau p y hz]
    refine (hχ _ _).trans (mul_le_mul_of_nonneg_left ?_ hLH)
    rw [sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
  rw [norm_mul]
  exact (mul_le_mul (norm_weyl_pair_poisson_div_le hq hf hH p y) hχ' (norm_nonneg _)
    (by positivity)).trans_eq (by ring)

/-- The cutoff-insertion remainder of the commutator divided by the semiclassical
scale. The multiplier is evaluated at the incoming endpoint rather than the midpoint. -/
@[expose] noncomputable def weylCutoffInsertionRemainder
    (H : ℝ) (q f : Space → Space → ℂ) (χ : Space → ℂ)
    (p : Space × Space) (y : Space) : ℂ :=
  (H : ℂ)⁻¹ * (weylPairCommutatorAmplitude q f p y -
    (weylPairPoissonAmplitude q f p y / Complex.I) * χ (y - (1 / 2 : ℝ) • (p.1 + p.2)))

/-- The product remainder and cutoff-insertion error together have one power
of the scale after division, with a quadratic shift moment. -/
theorem norm_weyl_cutoff_insertion_remainder_le
    {H Q F L : ℝ} {q f : Space → Space → ℂ} {χ : Space → ℂ}
    (hq : SemiclassicalWeylBounds H Q q) (hf : SemiclassicalWeylBounds H F f)
    (hH : 0 < H) (hL : 0 ≤ L)
    (hχ : ∀ y y', ‖χ y - χ y'‖ ≤ L * H * ‖y - y'‖)
    (hplateau : ∀ p y, weylPairPoissonAmplitude q f p y ≠ 0 → χ y = 1)
    (p : Space × Space) (y : Space) :
    ‖weylCutoffInsertionRemainder H q f χ p y‖ ≤
      H * (Q * F * (1 / 4 + L / 2) * (‖p.1‖ + ‖p.2‖) ^ 2) := by
  have h := norm_add_le
    (weylPairCommutatorAmplitude q f p y - weylPairPoissonAmplitude q f p y / Complex.I)
    ((weylPairPoissonAmplitude q f p y / Complex.I) *
      (1 - χ (y - (1 / 2 : ℝ) • (p.1 + p.2))))
  rw [show weylCutoffInsertionRemainder H q f χ p y = (H : ℂ)⁻¹ *
    ((weylPairCommutatorAmplitude q f p y - weylPairPoissonAmplitude q f p y / Complex.I) +
      ((weylPairPoissonAmplitude q f p y / Complex.I) *
        (1 - χ (y - (1 / 2 : ℝ) • (p.1 + p.2))))) by
      unfold weylCutoffInsertionRemainder
      ring, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH]
  refine (mul_le_mul_of_nonneg_left (h.trans (add_le_add
    (norm_weyl_pair_commutator_sub_poisson_le hq hf p y)
    (norm_weyl_pair_poisson_cutoff_insertion_le hq hf hH.le hL hχ hplateau p y)))
      (inv_nonneg.mpr hH.le)).trans_eq ?_
  field_simp

private theorem midpoint_sub_half_add_eq_input (x : Space) (p : Space × Space) :
    x - (1 / 2 : ℝ) • (p.1 + p.2) - (1 / 2 : ℝ) • (p.1 + p.2) =
      x - (p.1 + p.2) := by
  rw [sub_sub, ← add_smul]
  norm_num

/-- Small shifts cannot contribute when the threshold is constant in the incoming
frequency ball. The spatially constant part of the threshold is represented by
the zero shift. The exact products and the principal bracket both cancel there. -/
theorem weyl_cutoff_insertion_remainder_eq_zero_of_flat
    {H R : ℝ} {q f : Space → Space → ℂ} {χ : Space → ℂ} {p : Space × Space}
    {y : Space} (hR : 0 < R) (hs : ‖p.1‖ + ‖p.2‖ ≤ R)
    (hflat : ∃ c : ℂ, ∀ z t : Space, ‖t - y‖ ≤ R → q z t = if z = 0 then c else 0) :
    weylCutoffInsertionRemainder H q f χ p (y + (1 / 2 : ℝ) • (p.1 + p.2)) = 0 := by
  obtain ⟨c, hc⟩ := hflat
  let m := y + (1 / 2 : ℝ) • (p.1 + p.2)
  have hm : ‖m - y‖ < R := by
    dsimp only [m]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hb := (norm_add_le p.1 p.2).trans hs
    linarith
  have hm₁ : m + (1 / 2 : ℝ) • p.2 = y + (1 / 2 : ℝ) • p.1 + p.2 := by
    dsimp only [m]
    rw [smul_add, add_assoc y, add_assoc y, add_assoc, ← add_smul]
    norm_num
  have hm₂ : m - (1 / 2 : ℝ) • p.2 = y + (1 / 2 : ℝ) • p.1 := by
    dsimp only [m]
    rw [smul_add, ← add_assoc, add_sub_cancel_right]
  have h₁ : ‖m + (1 / 2 : ℝ) • p.2 - y‖ ≤ R := by
    rw [hm₁, add_assoc, add_sub_cancel_left]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith only [hs, norm_nonneg p.1]
  have h₂ : ‖m - (1 / 2 : ℝ) • p.2 - y‖ ≤ R := by
    rw [hm₂, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith only [hs, norm_nonneg p.1, norm_nonneg p.2]
  have hd : fderiv ℝ (q p.1) m = 0 := by
    have he : q p.1 =ᶠ[nhds m] fun _ ↦ if p.1 = 0 then c else 0 := by
      have hopen : IsOpen {t : Space | ‖t - y‖ < R} :=
        isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
      filter_upwards [hopen.mem_nhds hm] with t ht
      exact hc _ _ (le_of_lt ht)
    rw [he.fderiv_eq]
    exact (hasFDerivAt_const (𝕜 := ℝ) (x := m) (if p.1 = 0 then c else 0)).fderiv
  change weylCutoffInsertionRemainder H q f χ p m = _
  rw [weylCutoffInsertionRemainder, weylPairCommutatorAmplitude, weylComposeAmplitude,
    weylComposeAmplitude, weylPairPoissonAmplitude, hc _ _ h₁, hc _ _ h₂, hc _ _ hm.le, hd]
  have hz : (0 : Space →L[ℝ] ℂ) p.2 = 0 := rfl
  by_cases hp : p.1 = 0
  · simp [hp, hz, mul_comm c]
  · simp [hp, hz]


local notation "L²" => Lp ℂ 2 (volume : Measure Space)

/-- A measurable pair amplitude with an integrable shift majorant defines a bounded
operator on Fourier (L^2), with norm at most the mass of the majorant. -/
theorem exists_weyl_pair_integral_clm {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {a : Space × Space → Space → ℂ} {B : Space × Space → ℝ}
    (ha : Measurable (Function.uncurry a)) (hB : Measurable B) (hBi : Integrable B (μ.prod ν))
    (hdom : ∀ p y, ‖a p y‖ ≤ B p) :
    ∃ T : L² →L[ℂ] L², (∀ u : L², T u =ᵐ[volume] weylPairIntegral μ ν a u) ∧
      ‖T‖ ≤ ∫ p, B p ∂(μ.prod ν) := by
  let s (p : Space × Space) := p.1 + p.2
  have hs : Measurable s := measurable_fst.add measurable_snd
  have hKm : Measurable (fun xp : Space × (Space × Space) ↦
      a xp.2 (xp.1 - (1 / 2 : ℝ) • s xp.2)) := by
    exact ha.comp (measurable_snd.prodMk
      (measurable_fst.sub ((measurable_const (a := (1 / 2 : ℝ))).smul (hs.comp measurable_snd))))
  have hB₀ p : 0 ≤ B p := (norm_nonneg _).trans (hdom p 0)
  have h (u : L²) :=
    memLp_integral_of_norm_le_parametric_shift (σ := μ.prod ν) (g := ⇑u)
      (K := fun x p ↦ a p (x - (1 / 2 : ℝ) • s p) * u (x - s p)) hs
      (hKm.mul ((Lp.stronglyMeasurable u).measurable.comp
        (measurable_fst.sub (hs.comp measurable_snd))))
      hB hBi hB₀ (Lp.stronglyMeasurable u).measurable (Lp.memLp u)
      (fun x p ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hdom _ _) (norm_nonneg _))
  let F (u : L²) : L² := (h u).2.1.toLp (weylPairIntegral μ ν a u)
  have hF (u : L²) : F u =ᵐ[volume] weylPairIntegral μ ν a u := (h u).2.1.coeFn_toLp
  have hn (u : L²) : ‖F u‖ ≤ (∫ p, B p ∂(μ.prod ν)) * ‖u‖ := by
    change (eLpNorm (⇑(F u)) 2 volume).toReal ≤ _ * (eLpNorm (⇑u) 2 volume).toReal
    rw [eLpNorm_congr_ae (hF u), toReal_eLpNorm, toReal_eLpNorm]
    exact (h u).2.2
  let T : L² →ₗ[ℂ] L² :=
    { toFun := F
      map_add' := by
        intro u w
        have he := weyl_pair_integral_congr_ae (μ := μ) (ν := ν) (a := a)
          (Lp.stronglyMeasurable (u + w)).measurable
          ((Lp.stronglyMeasurable u).measurable.add (Lp.stronglyMeasurable w).measurable)
          (Lp.coeFn_add u w)
        apply Lp.ext
        filter_upwards [hF (u + w), hF u, hF w, Lp.coeFn_add (F u) (F w),
          he, (h u).1, (h w).1] with x h₁ h₂ h₃ h₄ h₅ hi hj
        change F (u + w) x = (F u + F w : L²) x
        rw [h₁, show (F u + F w : L²) x = F u x + F w x from h₄, h₂, h₃, h₅]
        simp only [weylPairIntegral, Pi.add_apply, mul_add]
        exact integral_add hi hj
      map_smul' := by
        intro c u
        have he := weyl_pair_integral_congr_ae (μ := μ) (ν := ν) (a := a)
          (Lp.stronglyMeasurable (c • u)).measurable
          ((Lp.stronglyMeasurable u).measurable.const_smul c)
          (Lp.coeFn_smul c u)
        apply Lp.ext
        filter_upwards [hF (c • u), hF u, Lp.coeFn_smul c (F u), he] with x h₁ h₂ h₃ h₄
        change F (c • u) x = (c • F u : L²) x
        rw [h₁, show (c • F u : L²) x = c • F u x from h₃, h₂, h₄]
        simp only [weylPairIntegral, Pi.smul_apply, mul_smul_comm, integral_smul] }
  exact ⟨T.mkContinuous _ hn, hF, T.mkContinuous_norm_le (integral_nonneg hB₀) hn⟩

private theorem measurable_weyl_cutoff_insertion_remainder
    {H Q F : ℝ} {q f : Space → Space → ℂ} {χ : Space → ℂ}
    (hq : SemiclassicalWeylBounds H Q q) (hf : SemiclassicalWeylBounds H F f)
    (hχ : Measurable χ) :
    Measurable (Function.uncurry (weylCutoffInsertionRemainder H q f χ)) := by
  have hm : Measurable (fun z : (Space × Space) × Space ↦
      z.2 - (1 / 2 : ℝ) • (z.1.1 + z.1.2)) := by fun_prop
  exact measurable_const.mul ((measurable_weyl_pair_commutator_amplitude hq.measurable
    hf.measurable).sub ((measurable_weyl_pair_poisson_div hq hf).mul (hχ.comp hm)))

private theorem integrable_weyl_pair_of_bound {μ ν : Measure Space}
    {a : Space × Space → Space → ℂ} {B : Space × Space → ℝ}
    {u : Space → ℂ} {U : ℝ}
    (ha : Measurable (Function.uncurry a)) (hBi : Integrable B (μ.prod ν))
    (hdom : ∀ p y, ‖a p y‖ ≤ B p) (hu : Measurable u)
    (hU : ∀ x, ‖u x‖ ≤ U) (x : Space) :
    Integrable (fun p : Space × Space ↦
      a p (x - (1 / 2 : ℝ) • (p.1 + p.2)) * u (x - (p.1 + p.2))) (μ.prod ν) := by
  have ha' : Measurable (fun p : Space × Space ↦ (p, x - (1 / 2 : ℝ) • (p.1 + p.2))) := by fun_prop
  have hu' : Measurable (fun p : Space × Space ↦ x - (p.1 + p.2)) := by fun_prop
  refine (hBi.mul_const U).mono' ((ha.comp ha').mul (hu.comp hu')).aestronglyMeasurable
    (.of_forall fun p ↦ ?_)
  have hB₀ := (norm_nonneg _).trans (hdom p 0)
  rw [norm_mul]
  exact mul_le_mul (hdom _ _) (hU _) (norm_nonneg _) hB₀

/-- Fourier multiplier cutoff insertion in the actual scalar Weyl commutator.
On bounded Fourier profiles the divided commutator is the Poisson operator on
the cutoff input, an error on the enlarged annulus, and a separated error.
The last operator uses only shifts exceeding the separation radius. -/
theorem weyl_level_gap_cutoff_insertion
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {H Q F L ρ : ℝ} {q f : Space → Space → ℂ} {χ : Space → ℂ}
    {G : Set Space}
    (hq : SemiclassicalWeylBounds H Q q) (hf : SemiclassicalWeylBounds H F f)
    (hH : 0 < H) (hL : 0 ≤ L) (hρ : 0 < ρ)
    (hχ : Measurable χ) (hχ₁ : ∀ y, ‖χ y‖ ≤ 1)
    (hLip : ∀ y y', ‖χ y - χ y'‖ ≤ L * H * ‖y - y'‖)
    (hplateau : ∀ p y, weylPairPoissonAmplitude q f p y ≠ 0 → χ y = 1)
    (hG : MeasurableSet G)
    (hflat : ∀ y ∉ G, ∃ c : ℂ, ∀ z t : Space, ‖t - y‖ ≤ ρ / H →
      q z t = if z = 0 then c else 0)
    (hm₁ : Integrable (fun p : Space × Space ↦ ‖p.1‖ + ‖p.2‖) (μ.prod ν))
    (hm₂ : Integrable (fun p : Space × Space ↦ (‖p.1‖ + ‖p.2‖) ^ 2) (μ.prod ν)) :
    let far := {p : Space × Space | ρ / H < ‖p.1‖ + ‖p.2‖}
    let A₀ := Q * F * (∫ p : Space × Space, (‖p.1‖ + ‖p.2‖) ∂(μ.prod ν))
    let M := Q * F * (1 / 4 + L / 2)
    ∃ A R E : L² →L[ℂ] L²,
      ‖A‖ ≤ A₀ ∧
      ‖R‖ ≤ H * M * (∫ p : Space × Space, (‖p.1‖ + ‖p.2‖) ^ 2 ∂(μ.prod ν)) ∧
      ‖E‖ ≤ H * M * (∫ p in far, (‖p.1‖ + ‖p.2‖) ^ 2 ∂(μ.prod ν)) ∧
      ∀ (u z g : L²), (∃ U : ℝ, ∀ x, ‖u x‖ ≤ U) →
        z =ᵐ[volume] (fun y ↦ χ y * u y) → g =ᵐ[volume] G.indicator (⇑u) →
        (fun x ↦ (H : ℂ)⁻¹ * (weylFourierOp μ q (weylFourierOp ν f u) x -
          weylFourierOp ν f (weylFourierOp μ q u) x)) =ᵐ[volume] ⇑(A z + R g + E u) := by
  classical
  intro far A₀ M
  let s (p : Space × Space) := ‖p.1‖ + ‖p.2‖
  let incoming (p : Space × Space) (y : Space) := y - (1 / 2 : ℝ) • (p.1 + p.2)
  let a (p : Space × Space) (y : Space) :=
    (H : ℂ)⁻¹ * (weylPairPoissonAmplitude q f p y / Complex.I)
  let d := weylCutoffInsertionRemainder H q f χ
  let e (p : Space × Space) (y : Space) :=
    if p ∈ far ∧ incoming p y ∉ G then d p y else 0
  have hs : Measurable s := measurable_fst.norm.add measurable_snd.norm
  have hfar : MeasurableSet far := measurableSet_lt measurable_const hs
  have ha : Measurable (Function.uncurry a) :=
    measurable_const.mul (measurable_weyl_pair_poisson_div hq hf)
  have hd : Measurable (Function.uncurry d) := measurable_weyl_cutoff_insertion_remainder hq hf hχ
  have hinc : Measurable (Function.uncurry incoming) := by
    dsimp only [incoming, Function.uncurry]
    fun_prop
  have he : Measurable (Function.uncurry e) := by
    convert hd.indicator ((measurable_fst hfar).inter (hinc hG.compl)) using 1
    funext p
    simp only [e, Set.indicator, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
      Function.uncurry]
  have hQ := (norm_nonneg _).trans (hq.norm_le 0 0)
  have hF := (norm_nonneg _).trans (hf.norm_le 0 0)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hab p y : ‖a p y‖ ≤ Q * F * s p := by
    dsimp only [a]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH]
    refine (mul_le_mul_of_nonneg_left (norm_weyl_pair_poisson_div_le hq hf hH.le p y)
      (inv_nonneg.mpr hH.le)).trans_eq ?_
    dsimp only [s]
    field_simp
  have hdb p y : ‖d p y‖ ≤ H * M * s p ^ 2 := by
    calc
      _ ≤ H * (Q * F * (1 / 4 + L / 2) * s p ^ 2) :=
        norm_weyl_cutoff_insertion_remainder_le hq hf hH hL hLip hplateau p y
      _ = _ := by dsimp only [M]; ring
  have heb p y : ‖e p y‖ ≤ far.indicator (fun p ↦ H * M * s p ^ 2) p := by
    by_cases hp : p ∈ far
    · rw [Set.indicator_of_mem hp]
      by_cases hi : incoming p y ∈ G
      · simp only [e, hp, hi, not_true_eq_false, and_false, ite_false, norm_zero]
        positivity
      · simpa only [e, hp, hi, not_false_eq_true, and_self, ite_true] using hdb p y
    · simp only [e, hp, false_and, ite_false, norm_zero, Set.indicator_of_notMem hp, le_refl]
  have hai := hm₁.const_mul (Q * F)
  have hdi := hm₂.const_mul (H * M)
  have hei := hdi.indicator hfar
  obtain ⟨A, hA, hAn⟩ := exists_weyl_pair_integral_clm ha
    (measurable_const.mul hs) hai hab
  obtain ⟨R, hR, hRn⟩ := exists_weyl_pair_integral_clm hd
    (measurable_const.mul (hs.pow_const 2)) hdi hdb
  obtain ⟨E, hE, hEn⟩ := exists_weyl_pair_integral_clm he
    ((measurable_const.mul (hs.pow_const 2)).indicator hfar) hei heb
  refine ⟨A, R, E, ?_, ?_, ?_, ?_⟩
  · simpa only [A₀, s, Pi.mul_apply, integral_const_mul] using hAn
  · simpa only [s, Pi.mul_apply, integral_const_mul] using hRn
  · simpa only [s, Pi.mul_apply, integral_indicator hfar, integral_const_mul] using hEn
  intro u z g hU hz hg
  obtain ⟨U, hU⟩ := hU
  have hu := (Lp.stronglyMeasurable u).measurable
  have hzu := hχ.mul hu
  have hgu := hu.indicator hG
  have hza : ∀ y, ‖χ y * u y‖ ≤ U := fun y ↦ by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ₁ y)).trans (hU y)
  have hga : ∀ y, ‖G.indicator (⇑u) y‖ ≤ U := fun y ↦ by
    by_cases hy : y ∈ G
    · simpa only [Set.indicator_of_mem hy] using hU y
    · simp only [Set.indicator_of_notMem hy, norm_zero]
      exact (norm_nonneg _).trans (hU y)
  have hz' := weyl_pair_integral_congr_ae (μ := μ) (ν := ν) (a := a)
    (Lp.stronglyMeasurable z).measurable hzu hz
  have hg' := weyl_pair_integral_congr_ae (μ := μ) (ν := ν) (a := d)
    (Lp.stronglyMeasurable g).measurable hgu hg
  filter_upwards [hA z, hR g, hE u, hz', hg', Lp.coeFn_add (A z + R g) (E u),
    Lp.coeFn_add (A z) (R g)] with x hxA hxR hxE hxz hxg hx₁ hx₂
  rw [hx₁]
  simp only [Pi.add_apply] at hx₂ ⊢
  rw [hx₂, hxA, hxR, hxE, hxz, hxg,
    weyl_fourier_commutator_eq_pairIntegral hq.measurable hf.measurable hu hq.norm_le hf.norm_le hU x]
  have ia := integrable_weyl_pair_of_bound ha hai hab hzu hza x
  have ir := integrable_weyl_pair_of_bound hd hdi hdb hgu hga x
  have ie := integrable_weyl_pair_of_bound he hei heb hu hU x
  simp only [weylPairIntegral, ← integral_const_mul]
  have iar : Integrable (fun p : Space × Space ↦
      a p (x - (1 / 2 : ℝ) • (p.1 + p.2)) * (χ * ⇑u) (x - (p.1 + p.2)) +
      d p (x - (1 / 2 : ℝ) • (p.1 + p.2)) * G.indicator (⇑u) (x - (p.1 + p.2))) (μ.prod ν) :=
    ia.add ir
  rw [← integral_add ia ir, ← integral_add iar ie]
  apply integral_congr_ae
  refine .of_forall fun p ↦ ?_
  let y := x - (p.1 + p.2)
  let m := x - (1 / 2 : ℝ) • (p.1 + p.2)
  have hy : incoming p m = y := midpoint_sub_half_add_eq_input x p
  have hm : m = y + (1 / 2 : ℝ) • (p.1 + p.2) := by
    change m - (1 / 2 : ℝ) • (p.1 + p.2) = y at hy
    exact eq_add_of_sub_eq hy
  have hsplit : d p m * u y = d p m * G.indicator (⇑u) y + e p m * u y := by
    by_cases hGy : y ∈ G
    · simp only [Set.indicator_of_mem hGy, e, hy, hGy, not_true_eq_false, and_false,
        ite_false, zero_mul, add_zero]
    · by_cases hp : p ∈ far
      · simp only [Set.indicator_of_notMem hGy, mul_zero, e, hy, hp, hGy, not_false_eq_true,
          and_self, ite_true, zero_add]
      · have hsmall : s p ≤ ρ / H := le_of_not_gt hp
        have hzero : d p m = 0 := by
          rw [hm]
          exact weyl_cutoff_insertion_remainder_eq_zero_of_flat (div_pos hρ hH)
            hsmall (hflat y hGy)
        simp only [hzero, zero_mul, e, hp, false_and, ite_false, add_zero]
  change (H : ℂ)⁻¹ * (weylPairCommutatorAmplitude q f p m * u y) =
    a p m * (χ y * u y) + d p m * G.indicator (⇑u) y + e p m * u y
  rw [add_assoc, ← hsplit]
  dsimp only [a, d]
  rw [weylCutoffInsertionRemainder, show m - (1 / 2 : ℝ) • (p.1 + p.2) = y from hy]
  ring

/-- On the separated branch, every extra absolute shift moment supplies a
power of the scale divided by the separation radius. -/
theorem weyl_level_gap_tail_moment_le
    {μ ν : Measure Space} {H ρ : ℝ} (hH : 0 < H) (hρ : 0 < ρ) (n : ℕ)
    (h₂ : Integrable (fun p : Space × Space ↦ (‖p.1‖ + ‖p.2‖) ^ 2) (μ.prod ν))
    (hn : Integrable (fun p : Space × Space ↦ (‖p.1‖ + ‖p.2‖) ^ (2 + n)) (μ.prod ν)) :
    (∫ p in {p : Space × Space | ρ / H < ‖p.1‖ + ‖p.2‖},
      (‖p.1‖ + ‖p.2‖) ^ 2 ∂(μ.prod ν)) ≤
      (H / ρ) ^ n * (∫ p : Space × Space, (‖p.1‖ + ‖p.2‖) ^ (2 + n) ∂(μ.prod ν)) := by
  let s (p : Space × Space) := ‖p.1‖ + ‖p.2‖
  let far := {p | ρ / H < s p}
  have hfar : MeasurableSet far :=
    measurableSet_lt measurable_const (measurable_fst.norm.add measurable_snd.norm)
  rw [← integral_indicator hfar, ← integral_const_mul]
  apply integral_mono (h₂.indicator hfar) (hn.const_mul _)
  intro p
  change far.indicator (fun p ↦ s p ^ 2) p ≤ (H / ρ) ^ n * s p ^ (2 + n)
  by_cases hp : p ∈ far
  · rw [Set.indicator_of_mem hp, pow_add, ← mul_left_comm, ← mul_pow]
    have hs : 1 ≤ H / ρ * s p := by
      have h : ρ / H ≤ s p := le_of_lt hp
      rw [div_mul_eq_mul_div, le_div_iff₀ hρ, one_mul, mul_comm H]
      exact (div_le_iff₀ hH).mp h
    simpa only [one_pow, mul_one] using
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hs n) (sq_nonneg (s p))
  · rw [Set.indicator_of_notMem hp]
    positivity

/-- Apply the integrated annular gap estimate to the operator sum furnished by
cutoff insertion. The annular error is measured on the projected input, and
the separated error uses the tail operator norm on the full input. -/
theorem weighted_level_gap_commutator_bound_of_cutoff_operators
    {a b C M : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    {H p θ X Y T₁ T₂ : ℝ → ℝ} {u z g : ℝ → L²}
    {A R E : ℝ → L² →L[ℂ] L²}
    (hH : ∀ t ∈ Set.Icc a b, 0 < H t ∧ H t ≤ 1)
    (hp : ∀ t ∈ Set.Icc a b, 0 ≤ p t) (hθ : ∀ t ∈ Set.Icc a b, |θ t| ≤ 1)
    (hA : ∀ t ∈ Set.Icc a b, ‖A t‖ ≤ M) (hR : ∀ t ∈ Set.Icc a b, ‖R t‖ ≤ H t * M)
    (hsep : ∀ t ∈ Set.Icc a b, p t ^ 2 * (‖E t‖ * ‖u t‖) ^ 2 ≤ T₂ t)
    (hcost : ∀ t ∈ Set.Icc a b, p t * ‖g t‖ ≤
      2 * ((Real.log (H t)⁻¹) ^ (1 / 4 : ℝ) * H t ^ (-(1 / 32) : ℝ)) * (X t + Y t)) :
    let v := fun t ↦ A t (z t) + R t (g t) + E t (u t)
    let localMass := fun t ↦ p t ^ 2 * H t ^ (1 / 2 : ℝ) * ‖g t‖ ^ 2
    let energy := fun t ↦ θ t ^ 2 * p t ^ 2 * H t ^ (1 / 2 : ℝ) * (H t)⁻¹ * ‖z t‖ ^ 2
    let density := fun t ↦ H t ^ (1 / 4 : ℝ) * (X t ^ 2 + Y t ^ 2)
    IntervalIntegrable (fun t ↦ (θ t * p t) ^ 2 * ‖v t‖ ^ 2) volume a b →
    IntervalIntegrable localMass volume a b →
    IntervalIntegrable energy volume a b →
    IntervalIntegrable density volume a b →
    IntervalIntegrable T₁ volume a b → IntervalIntegrable T₂ volume a b →
    (∫ t in a..b, energy t) ≤ (∫ t in a..b, C * localMass t + T₁ t) →
    (∫ t in a..b, (θ t * p t) ^ 2 * ‖v t‖ ^ 2) ≤
      ∫ t in a..b, (48 * M ^ 2 * (C + 1)) * density t + 3 * M ^ 2 * T₁ t + 3 * T₂ t := by
  intro v localMass energy density hv hm he hd ht₁ ht₂ henergy
  let r := fun t ↦ (H t)⁻¹ • R t (g t)
  apply weighted_level_gap_commutator_bound hab hC (v := v) (r := r)
    (A := fun t ↦ (A t).restrictScalars ℝ) (e := fun t ↦ E t (u t))
    hH hp hθ (fun t _ ↦ norm_nonneg (g t)) hA ?_ ?_ ?_ hcost hv hm he hd ht₁ ht₂ henergy
  · intro t ht
    have hpos := (hH t ht).1
    dsimp only [r]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
    calc
      _ ≤ (H t)⁻¹ * ((H t * M) * ‖g t‖) :=
        mul_le_mul_of_nonneg_left (((R t).le_opNorm (g t)).trans
          (mul_le_mul_of_nonneg_right (hR t ht) (norm_nonneg _))) (inv_nonneg.mpr hpos.le)
      _ = M * ‖g t‖ := by rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  · intro t ht
    change A t (z t) + R t (g t) + E t (u t) =
      A t (z t) + H t • ((H t)⁻¹ • R t (g t)) + E t (u t)
    rw [smul_inv_smul₀ (hH t ht).1.ne']
  · intro t ht
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      ((E t).le_opNorm (u t)) 2) (sq_nonneg _)).trans (hsep t ht)

/-- The common-midpoint defect when a Weyl pair operator is followed on the
right by a Weyl cutoff. The third shift is that of the cutoff itself. -/
@[expose] noncomputable def weylPairCutoffProductRemainder
    (a : Space × Space → Space → ℂ) (χ : Space → Space → ℂ)
    (p : Space × Space) (z y : Space) : ℂ :=
  a p (y + (1 / 2 : ℝ) • z) * χ z (y - (1 / 2 : ℝ) • (p.1 + p.2)) -
    a p y * χ z y

/-- The triple-shift product defect has one semiclassical power, from one
frequency increment of either factor. -/
theorem norm_weyl_pair_cutoff_product_remainder_le
    {H D : ℝ} {B C : Space × Space → ℝ}
    {a : Space × Space → Space → ℂ} {χ : Space → Space → ℂ}
    (hB : ∀ p y, ‖a p y‖ ≤ B p) (hχ : ∀ z y, ‖χ z y‖ ≤ D)
    (haLip : ∀ p y y', ‖a p y - a p y'‖ ≤ H * C p * ‖y - y'‖)
    (hχLip : ∀ z y y', ‖χ z y - χ z y'‖ ≤ H * D * ‖y - y'‖)
    (p : Space × Space) (z y : Space) :
    ‖weylPairCutoffProductRemainder a χ p z y‖ ≤
      H * D * (C p * ‖z‖ + B p * ‖p.1 + p.2‖) / 2 := by
  let e := (1 / 2 : ℝ) • z
  let d := (1 / 2 : ℝ) • (p.1 + p.2)
  have h₁ : ‖a p (y + e) - a p y‖ ≤ H * C p * ((1 / 2 : ℝ) * ‖z‖) := by
    simpa only [e, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] using haLip p (y + e) y
  have h₂ : ‖χ z (y - d) - χ z y‖ ≤ H * D * ((1 / 2 : ℝ) * ‖p.1 + p.2‖) := by
    simpa only [d, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] using hχLip z (y - d) y
  change ‖a p (y + e) * χ z (y - d) - a p y * χ z y‖ ≤ _
  rw [show a p (y + e) * χ z (y - d) - a p y * χ z y =
    (a p (y + e) - a p y) * χ z (y - d) + a p y * (χ z (y - d) - χ z y) by ring]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul]
  calc
    _ ≤ H * C p * ((1 / 2 : ℝ) * ‖z‖) * D +
        B p * (H * D * ((1 / 2 : ℝ) * ‖p.1 + p.2‖)) :=
      add_le_add (mul_le_mul h₁ (hχ _ _) (norm_nonneg _) (by
        exact (norm_nonneg _).trans h₁))
        (mul_le_mul (hB _ _) h₂ (norm_nonneg _) ((norm_nonneg _).trans (hB p y)))
    _ = _ := by ring

private theorem weyl_pair_cutoff_midpoint_left (x s z : Space) :
    x - (1 / 2 : ℝ) • (s + z) + (1 / 2 : ℝ) • z = x - (1 / 2 : ℝ) • s := by
  rw [smul_add, sub_add_eq_sub_sub, sub_add_cancel]

private theorem weyl_pair_cutoff_midpoint_right (x s z : Space) :
    x - (1 / 2 : ℝ) • (s + z) - (1 / 2 : ℝ) • s = x - s - (1 / 2 : ℝ) • z := by
  rw [smul_add, sub_add_eq_sub_sub, sub_right_comm _ ((1 / 2 : ℝ) • s),
    sub_sub, ← add_smul]
  norm_num
  exact sub_right_comm _ _ _

/-- Compose the actual pair Weyl action with a spatially dependent Weyl cutoff.
The first triple integral is their common-midpoint product and the second
uses the explicit cutoff product defect. -/
theorem weyl_pair_integral_comp_cutoff
    {μ ν τ : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure τ]
    {a : Space × Space → Space → ℂ} {χ : Space → Space → ℂ} {u : Space → ℂ}
    {B : Space × Space → ℝ} {D U : ℝ}
    (ha : Measurable (Function.uncurry a)) (hχ : Measurable (Function.uncurry χ))
    (hu : Measurable u) (hB : Integrable B (μ.prod ν))
    (haB : ∀ p y, ‖a p y‖ ≤ B p) (hχD : ∀ z y, ‖χ z y‖ ≤ D)
    (huU : ∀ y, ‖u y‖ ≤ U) (x : Space) :
    let s := fun r : (Space × Space) × Space ↦ r.1.1 + r.1.2 + r.2
    let m := fun r ↦ x - (1 / 2 : ℝ) • s r
    weylPairIntegral μ ν a (weylFourierOp τ χ u) x =
      (∫ r, a r.1 (m r) * χ r.2 (m r) * u (x - s r) ∂((μ.prod ν).prod τ)) +
      ∫ r, weylPairCutoffProductRemainder a χ r.1 r.2 (m r) * u (x - s r) ∂((μ.prod ν).prod τ) := by
  intro s m
  let shifted (r : (Space × Space) × Space) :=
    a r.1 (m r + (1 / 2 : ℝ) • r.2) *
      χ r.2 (m r - (1 / 2 : ℝ) • (r.1.1 + r.1.2)) * u (x - s r)
  let central (r : (Space × Space) × Space) :=
    a r.1 (m r) * χ r.2 (m r) * u (x - s r)
  have hD := (norm_nonneg _).trans (hχD 0 0)
  have hU := (norm_nonneg _).trans (huU 0)
  have hs : Measurable s := (measurable_fst.comp measurable_fst).add
    (measurable_snd.comp measurable_fst) |>.add measurable_snd
  have hm : Measurable m :=
    measurable_const.sub ((measurable_const (a := (1 / 2 : ℝ))).smul hs)
  have hInt {l r : (Space × Space) × Space → Space} (hl : Measurable l) (hr : Measurable r) :
      Integrable (fun v ↦ a v.1 (l v) * χ v.2 (r v) * u (x - s v)) ((μ.prod ν).prod τ) := by
    refine ((hB.mul_const (D * U)).comp_fst (ν := τ)).mono'
      (((ha.comp (measurable_fst.prodMk hl)).mul (hχ.comp (measurable_snd.prodMk hr))).mul
        (hu.comp (measurable_const.sub hs))).aestronglyMeasurable (.of_forall fun v ↦ ?_)
    have hb := (norm_nonneg _).trans (haB v.1 0)
    rw [norm_mul, norm_mul, mul_assoc]
    exact mul_le_mul (haB _ _) (mul_le_mul (hχD _ _) (huU _)
      (norm_nonneg _) hD) (by positivity) hb
  have hi : Integrable shifted ((μ.prod ν).prod τ) :=
    hInt (hm.add ((measurable_const (a := (1 / 2 : ℝ))).smul measurable_snd))
      (hm.sub ((measurable_const (a := (1 / 2 : ℝ))).smul
        ((measurable_fst.comp measurable_fst).add (measurable_snd.comp measurable_fst))))
  have hc : Integrable central ((μ.prod ν).prod τ) := hInt hm hm
  have he : Integrable (fun r ↦ weylPairCutoffProductRemainder a χ r.1 r.2 (m r) * u (x - s r))
      ((μ.prod ν).prod τ) := by
    refine (hi.sub hc).congr (.of_forall fun r ↦ ?_)
    simp only [shifted, central, Pi.sub_apply, weylPairCutoffProductRemainder, sub_mul]
  rw [← integral_add hc he]
  trans ∫ r, shifted r ∂((μ.prod ν).prod τ)
  · rw [integral_prod _ hi]
    unfold weylPairIntegral
    apply integral_congr_ae
    refine .of_forall fun p ↦ ?_
    unfold weylFourierOp
    dsimp only
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine .of_forall fun z ↦ ?_
    dsimp only [shifted, s, m]
    rw [weyl_pair_cutoff_midpoint_left, weyl_pair_cutoff_midpoint_right, mul_assoc]
    simp only [sub_add_eq_sub_sub]
  · apply integral_congr_ae
    refine .of_forall fun r ↦ ?_
    simp only [shifted, central, weylPairCutoffProductRemainder, sub_mul, add_sub_cancel]

/-- The triple-shift cutoff product defect maps Fourier (L^2) to itself.
Its norm uses one shift moment of the differentiated factor's partner. -/
theorem memLp_weyl_pair_cutoff_product_remainder
    {μ ν τ : Measure Space} [SFinite μ] [SFinite ν] [IsFiniteMeasure τ]
    {H D : ℝ} {B C : Space × Space → ℝ}
    {a : Space × Space → Space → ℂ} {χ : Space → Space → ℂ} {u : Space → ℂ}
    (hH : 0 ≤ H) (hD : 0 ≤ D) (hC₀ : ∀ p, 0 ≤ C p)
    (ha : Measurable (Function.uncurry a)) (hχ : Measurable (Function.uncurry χ))
    (hB : ∀ p y, ‖a p y‖ ≤ B p) (hχD : ∀ z y, ‖χ z y‖ ≤ D)
    (haLip : ∀ p y y', ‖a p y - a p y'‖ ≤ H * C p * ‖y - y'‖)
    (hχLip : ∀ z y y', ‖χ z y - χ z y'‖ ≤ H * D * ‖y - y'‖)
    (hC : Measurable C) (hBm : Measurable B)
    (hCi : Integrable C (μ.prod ν))
    (hBi : Integrable (fun p ↦ B p * ‖p.1 + p.2‖) (μ.prod ν))
    (hτ : Integrable (fun z : Space ↦ ‖z‖) τ) (hu : Measurable u)
    (hu₂ : MemLp u 2 volume) :
    let s := fun r : (Space × Space) × Space ↦ r.1.1 + r.1.2 + r.2
    let v := fun x ↦ ∫ r, weylPairCutoffProductRemainder a χ r.1 r.2
      (x - (1 / 2 : ℝ) • s r) * u (x - s r) ∂((μ.prod ν).prod τ)
    MemLp v 2 volume ∧ lpNorm v 2 volume ≤
      (H * D / 2) * ((∫ p, C p ∂(μ.prod ν)) * (∫ z : Space, ‖z‖ ∂τ) +
        (∫ p, B p * ‖p.1 + p.2‖ ∂(μ.prod ν)) * (∫ _ : Space, (1 : ℝ) ∂τ)) *
        lpNorm u 2 volume := by
  intro s v
  let W (r : (Space × Space) × Space) :=
    C r.1 * ‖r.2‖ + B r.1 * ‖r.1.1 + r.1.2‖
  have hs : Measurable s := ((measurable_fst.comp measurable_fst).add
    (measurable_snd.comp measurable_fst)).add measurable_snd
  have hjoin : Measurable (fun r : (Space × Space) × Space ↦ r.1.1 + r.1.2) :=
    (measurable_fst.comp measurable_fst).add (measurable_snd.comp measurable_fst)
  have hW : Measurable W := ((hC.comp measurable_fst).mul measurable_snd.norm).add
    ((hBm.comp measurable_fst).mul hjoin.norm)
  have hWi : Integrable W ((μ.prod ν).prod τ) := (hCi.mul_prod hτ).add (hBi.comp_fst τ)
  have hW₀ r : 0 ≤ W r := add_nonneg (mul_nonneg (hC₀ _) (norm_nonneg _))
    (mul_nonneg ((norm_nonneg _).trans (hB _ 0)) (norm_nonneg _))
  let K (x : Space) (r : (Space × Space) × Space) :=
    weylPairCutoffProductRemainder a χ r.1 r.2 (x - (1 / 2 : ℝ) • s r) * u (x - s r)
  have ht : Measurable (fun xr : Space × ((Space × Space) × Space) ↦ xr.1 - s xr.2) :=
    measurable_fst.sub (hs.comp measurable_snd)
  have hm : Measurable (fun xr : Space × ((Space × Space) × Space) ↦
      xr.1 - (1 / 2 : ℝ) • s xr.2) :=
    measurable_fst.sub ((measurable_const (a := (1 / 2 : ℝ))).smul (hs.comp measurable_snd))
  have hp : Measurable (fun xr : Space × ((Space × Space) × Space) ↦ xr.2.1) :=
    measurable_fst.comp measurable_snd
  have hz : Measurable (fun xr : Space × ((Space × Space) × Space) ↦ xr.2.2) :=
    measurable_snd.comp measurable_snd
  have hleft := ha.comp (hp.prodMk (hm.add ((measurable_const (a := (1 / 2 : ℝ))).smul hz)))
  have hright := hχ.comp (hz.prodMk (hm.sub
    ((measurable_const (a := (1 / 2 : ℝ))).smul (hjoin.comp measurable_snd))))
  have hK : Measurable (Function.uncurry K) :=
    ((hleft.mul hright).sub ((ha.comp (hp.prodMk hm)).mul (hχ.comp (hz.prodMk hm)))).mul (hu.comp ht)
  have hdom x r : ‖K x r‖ ≤ ((H * D / 2) * W r) * ‖u (x - s r)‖ := by
    change ‖weylPairCutoffProductRemainder a χ r.1 r.2 (x - (1 / 2 : ℝ) • s r) *
      u (x - s r)‖ ≤ _
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ((norm_weyl_pair_cutoff_product_remainder_le
      hB hχD haLip hχLip _ _ _).trans_eq ?_) (norm_nonneg _)
    dsimp only [W]
    ring
  obtain ⟨_, hv, hvn⟩ := memLp_integral_of_norm_le_parametric_shift hs hK
    (measurable_const.mul hW) (hWi.const_mul (H * D / 2))
    (fun r ↦ mul_nonneg (by positivity) (hW₀ r)) hu hu₂ hdom
  refine ⟨hv, hvn.trans_eq ?_⟩
  congr 1
  simp only [Pi.mul_apply, integral_const_mul]
  congr 1
  change (∫ r : (Space × Space) × Space, C r.1 * ‖r.2‖ +
    B r.1 * ‖r.1.1 + r.1.2‖ ∂((μ.prod ν).prod τ)) = _
  rw [integral_add (hCi.mul_prod hτ) (hBi.comp_fst τ), integral_prod_mul]
  calc
    _ = _ := by
      congr 1
      simpa only [mul_one] using integral_prod_mul (μ := μ.prod ν) (ν := τ)
        (fun p : Space × Space ↦ B p * ‖p.1 + p.2‖) (fun _ : Space ↦ (1 : ℝ))

private theorem norm_increment_le_of_global_fderiv_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {B : ℝ} (hg : Differentiable ℝ g) (hB : ∀ x, ‖fderiv ℝ g x‖ ≤ B)
    (x y : E) : ‖g x - g y‖ ≤ B * ‖x - y‖ := by
  simpa only [add_sub_cancel] using
    norm_sub_le_of_segment_fderiv_bound hg y (x - y) (fun t _ ↦ hB (y + t • (x - y)))

private theorem norm_mul_increment_le (a b c d : ℂ) :
    ‖a * b - c * d‖ ≤ ‖a - c‖ * ‖b‖ + ‖c‖ * ‖b - d‖ := by
  rw [show a * b - c * d = (a - c) * b + c * (b - d) by ring]
  simpa only [norm_mul] using norm_add_le ((a - c) * b) (c * (b - d))

/-- One frequency increment of the divided principal bracket costs one
semiclassical power and one shift moment. This supplies the principal
factor's increment bound in the spatial Weyl cutoff product formula. -/
theorem norm_weyl_pair_scaled_poisson_increment_le
    {H Q F : ℝ} {q f : Space → Space → ℂ} (hH : 0 < H)
    (hq : SemiclassicalWeylBounds H Q q) (hf : SemiclassicalWeylBounds H F f)
    (p : Space × Space) (x y : Space) :
    ‖(H : ℂ)⁻¹ * (weylPairPoissonAmplitude q f p x / Complex.I) -
      (H : ℂ)⁻¹ * (weylPairPoissonAmplitude q f p y / Complex.I)‖ ≤
      H * (2 * Q * F * (‖p.1‖ + ‖p.2‖)) * ‖x - y‖ := by
  have hQ := (norm_nonneg _).trans (hq.norm_le 0 0)
  have hF := (norm_nonneg _).trans (hf.norm_le 0 0)
  have hdiff {g : Space → ℂ} (hg : ContDiff ℝ 2 g) : Differentiable ℝ (fderiv ℝ g) :=
    (contDiff_one_iff_fderiv.mp (contDiff_succ_iff_fderiv.mp hg).2.2).1
  have hinc (g : Space → Space → ℂ) (D : ℝ) (hg : SemiclassicalWeylBounds H D g)
      (z w : Space) :
      ‖fderiv ℝ (g z) x w - fderiv ℝ (g z) y w‖ ≤ D * H ^ 2 * ‖x - y‖ * ‖w‖ := by
    change ‖(fderiv ℝ (g z) x - fderiv ℝ (g z) y) w‖ ≤ _
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right
        (norm_increment_le_of_global_fderiv_bound (hdiff (hg.contDiff z))
          (hg.norm_fderiv_fderiv_le z) x y) (norm_nonneg _))
  have hqin := norm_increment_le_of_global_fderiv_bound
    ((hq.contDiff p.1).differentiable (by norm_num)) (hq.norm_fderiv_le p.1) x y
  have hfin := norm_increment_le_of_global_fderiv_bound
    ((hf.contDiff p.2).differentiable (by norm_num)) (hf.norm_fderiv_le p.2) x y
  have hqd := (ContinuousLinearMap.le_opNorm (fderiv ℝ (q p.1) y) p.2).trans
    (mul_le_mul_of_nonneg_right (hq.norm_fderiv_le _ _) (norm_nonneg _))
  have hfd := (ContinuousLinearMap.le_opNorm (fderiv ℝ (f p.2) x) p.1).trans
    (mul_le_mul_of_nonneg_right (hf.norm_fderiv_le _ _) (norm_nonneg _))
  have h₁ : ‖fderiv ℝ (q p.1) x p.2 * f p.2 x - fderiv ℝ (q p.1) y p.2 * f p.2 y‖ ≤
      Q * H ^ 2 * ‖x - y‖ * ‖p.2‖ * F + Q * H * ‖p.2‖ * (F * H * ‖x - y‖) :=
    (norm_mul_increment_le _ _ _ _).trans (add_le_add
      (mul_le_mul (hinc q Q hq p.1 p.2) (hf.norm_le _ _) (norm_nonneg _) (by positivity))
      (mul_le_mul hqd hfin (norm_nonneg _) (by positivity)))
  have h₂ : ‖q p.1 x * fderiv ℝ (f p.2) x p.1 - q p.1 y * fderiv ℝ (f p.2) y p.1‖ ≤
      Q * H * ‖x - y‖ * (F * H * ‖p.1‖) + Q * (F * H ^ 2 * ‖x - y‖ * ‖p.1‖) :=
    (norm_mul_increment_le _ _ _ _).trans (add_le_add
      (mul_le_mul hqin hfd (norm_nonneg _) (by positivity))
      (mul_le_mul (hq.norm_le _ _) (hinc f F hf p.2 p.1) (norm_nonneg _) hQ))
  have hP (w : Space) : weylPairPoissonAmplitude q f p w / Complex.I =
      fderiv ℝ (q p.1) w p.2 * f p.2 w - q p.1 w * fderiv ℝ (f p.2) w p.1 := by
    rw [weylPairPoissonAmplitude]
    field_simp [Complex.I_ne_zero]
  rw [hP, hP, ← mul_sub, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH]
  rw [sub_sub_sub_comm]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h₁ h₂))
    (inv_nonneg.mpr hH.le)).trans_eq ?_
  field_simp
  ring

end NLW

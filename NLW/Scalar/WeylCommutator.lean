module

public import NLW.Scalar.WeylPairOrder

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # First-order expansion of a scalar Weyl commutator

Exchanging the two Fourier shifts cancels the scalar product and reverses the
linear midpoint correction. The difference of the quadratic remainders has
the same Sobolev order as either composition remainder.
-/

public section

namespace NLW

open MeasureTheory
open scoped ENNReal Topology

/-- The Fourier shift amplitude of the Poisson bracket in the convention
`∂ξ q · ∂y f - ∂y q · ∂ξ f`, with each spatial derivative contributing `i`
times its shift. -/
@[expose] noncomputable def weylPairPoissonAmplitude (q f : Space → Space → ℂ)
    (p : Space × Space) (x : Space) : ℂ :=
  fderiv ℝ (q p.1) x p.2 * (Complex.I * f p.2 x) -
    (Complex.I * q p.1 x) * fderiv ℝ (f p.2) x p.1

/-- After exchanging shifts, the scalar order-zero terms cancel exactly and the
first-order corrections add to the Fourier Poisson amplitude divided by `i`. -/
theorem weyl_pair_taylor_sub_swap (q f : Space → Space → ℂ) (p : Space × Space) (x : Space) :
    weylPairTaylorAmplitude q f p x - weylPairTaylorAmplitude f q p.swap x =
      (2 : ℂ) * weylShiftCorrection (q p.1) (f p.2) x p.1 p.2 ∧
    weylPairTaylorAmplitude q f p x - weylPairTaylorAmplitude f q p.swap x =
      weylPairPoissonAmplitude q f p x / Complex.I := by
  have h :
      weylPairTaylorAmplitude q f p x - weylPairTaylorAmplitude f q p.swap x =
        (2 : ℂ) * weylShiftCorrection (q p.1) (f p.2) x p.1 p.2 := by
    simp only [weylPairTaylorAmplitude, Prod.fst_swap, Prod.snd_swap]
    rw [weyl_shift_correction_swap (q p.1) (f p.2) x p.1 p.2]
    ring
  refine ⟨h, ?_⟩
  rw [h, weyl_shift_correction_eq_fourier_bracket, weylPairPoissonAmplitude]
  field_simp [Complex.I_ne_zero]

/-- The commutator remainder is the difference of the two ordered composition
remainders. -/
@[expose] noncomputable def weylCommutatorRemainder (μ ν : Measure Space)
    (q f : Space → Space → ℂ) (v : Space → ℂ) (x : Space) : ℂ :=
  weylPairIntegral μ ν (weylPairRemainderAmplitude q f) v x -
    weylPairIntegral ν μ (weylPairRemainderAmplitude f q) v x

private theorem weyl_pair_integral_sub_swap {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    (a b : Space × Space → Space → ℂ) (v : Space → ℂ) (x : Space)
    (ha : Integrable (fun p : Space × Space ↦
      a p (x - (1 / 2 : ℝ) • (p.1 + p.2)) * v (x - (p.1 + p.2))) (μ.prod ν))
    (hb : Integrable (fun p : Space × Space ↦
      b p (x - (1 / 2 : ℝ) • (p.1 + p.2)) * v (x - (p.1 + p.2))) (ν.prod μ)) :
    weylPairIntegral μ ν a v x - weylPairIntegral ν μ b v x =
      weylPairIntegral μ ν (fun p y ↦ a p y - b p.swap y) v x := by
  let K (p : Space × Space) :=
    b p (x - (1 / 2 : ℝ) • (p.1 + p.2)) * v (x - (p.1 + p.2))
  change _ - (∫ p, K p ∂(ν.prod μ)) = _
  have hK : Integrable (fun p : Space × Space ↦ K p.swap) (μ.prod ν) := hb.swap
  rw [← integral_prod_swap K, weylPairIntegral, ← integral_sub ha hK]
  unfold weylPairIntegral
  apply integral_congr_ae
  refine .of_forall fun p ↦ ?_
  simp only [K, Prod.fst_swap, Prod.snd_swap, add_comm p.2 p.1, sub_mul]

private theorem integrable_weyl_compose_of_pair_moments {μ ν : Measure Space}
    {q f : Space → Space → ℂ} {v : Space → ℂ} {r j k D : ℝ}
    (hq : WeylAmplitudeBounds q j) (hf : WeylAmplitudeBounds f k)
    (hj : j ≤ 3) (hk : k ≤ 3)
    (hμ : Integrable (weylPairMoment r (j + k - 2)) μ)
    (hν : Integrable (weylPairMoment r (j + k - 2)) ν)
    (hv : Measurable v) (hvD : ∀ y, ‖v y‖ ≤ D) (x : Space) :
    Integrable (fun p : Space × Space ↦ weylComposeAmplitude q f p.1 p.2
      (x - (1 / 2 : ℝ) • (p.1 + p.2)) * v (x - (p.1 + p.2))) (μ.prod ν) := by
  have hgrowth {a : Space → Space → ℂ} {s : ℝ} (ha : WeylAmplitudeBounds a s)
      (hs : s ≤ 3) : 0 ≤ ha.C₀ ∧ ∀ z y, ‖a z y‖ ≤ ha.C₀ * (1 + ‖z‖ + ‖y‖) ^ (3 : ℕ) := by
    have hC : 0 ≤ ha.C₀ := nonneg_of_mul_nonneg_left
      ((norm_nonneg _).trans (ha.norm_le 0 0))
      (Real.rpow_pos_of_pos (japaneseBracket_pos _) _)
    refine ⟨hC, fun z y ↦ (ha.norm_le z y).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
    have hy := japaneseBracket_add_le (0 : Space) y
    simp only [zero_add, japaneseBracket, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      add_zero, Real.sqrt_one] at hy
    refine (Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket y) hs).trans ?_
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact pow_le_pow_left₀ (japaneseBracket_pos y).le
      (hy.trans (add_le_add_left
        (le_add_of_nonneg_right (norm_nonneg z) : (1 : ℝ) ≤ 1 + ‖z‖) ‖y‖)) _
  have hmoment {σ : Measure Space} (hσ : Integrable (weylPairMoment r (j + k - 2)) σ)
      (d : ℕ) (hd : (d : ℝ) ≤ 6) : Integrable (fun z : Space ↦ (1 + ‖z‖) ^ d) σ := by
    refine hσ.mono' (by fun_prop) (.of_forall fun z ↦ ?_)
    have hz : 1 + ‖z‖ ≤ 2 * japaneseBracket z := by
      simpa only [two_mul] using add_le_add (one_le_japaneseBracket z) (norm_le_japaneseBracket z)
    rw [Real.norm_of_nonneg (by positivity)]
    refine (pow_le_pow_left₀ (by positivity) hz d).trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ((le_add_of_nonneg_right (norm_nonneg z)).trans hz)
      (by linarith only [hd, abs_nonneg (r - (j + k - 2)), abs_nonneg (j + k - 2)])
  obtain ⟨hCq, hQ⟩ := hgrowth hq hj
  obtain ⟨hCf, hF⟩ := hgrowth hf hk
  exact integrable_weyl_compose_integrand hq.measurable hf.measurable hv hCq hCf
    hQ hF hvD (hmoment hμ (3 + 3) (by norm_num)) (hmoment hν 3 (by norm_num)) x

private theorem measurable_weyl_midpoint_remainder {q f : Space → Space → ℂ} {j k : ℝ}
    (hq : WeylAmplitudeBounds q j) (hf : WeylAmplitudeBounds f k) (x : Space) :
    Measurable (fun p : Space × Space ↦ weylPairRemainderAmplitude q f p
      (x - (1 / 2 : ℝ) • (p.1 + p.2))) := by
  let m (p : Space × Space) := x - (1 / 2 : ℝ) • (p.1 + p.2)
  let g (p : Space × Space) (t : ℝ) :=
    q p.1 (m p + t • ((1 / 2 : ℝ) • p.2)) *
      f p.2 (m p + t • (-(1 / 2 : ℝ) • p.1))
  have hg (t : ℝ) : Measurable (fun p ↦ g p t) := by
    have hqarg : Measurable (fun p : Space × Space ↦ (p.1, m p + t • ((1 / 2 : ℝ) • p.2))) := by
      dsimp only [m]
      fun_prop
    have hfarg : Measurable (fun p : Space × Space ↦ (p.2, m p + t • (-(1 / 2 : ℝ) • p.1))) := by
      dsimp only [m]
      fun_prop
    exact (hq.measurable.comp hqarg).mul (hf.measurable.comp hfarg)
  have hderiv (p : Space × Space) : HasDerivAt (g p)
      (weylShiftCorrection (q p.1) (f p.2) (m p) p.1 p.2) 0 := by
    have hline (a : Space → ℂ) (ha : Differentiable ℝ a) (u : Space) :
        HasDerivAt (fun t : ℝ ↦ a (m p + t • u)) (fderiv ℝ a (m p) u) 0 := by
      have hl := ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add (m p)
      simpa only [Function.comp_def, one_smul, zero_smul, add_zero] using
        ((ha (m p + (0 : ℝ) • u)).hasFDerivAt.comp_hasDerivAt 0 hl)
    have hQ := hline (q p.1) ((hq.contDiff p.1).differentiable (by norm_num)) ((1 / 2 : ℝ) • p.2)
    have hF := hline (f p.2) ((hf.contDiff p.2).differentiable (by norm_num)) (-(1 / 2 : ℝ) • p.1)
    convert hQ.mul hF using 1
    simp only [weylShiftCorrection, zero_smul, add_zero, map_smul, Complex.real_smul,
      Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one]
    ring
  let t (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have ht : Filter.Tendsto t Filter.atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall ?_⟩
    intro n
    exact (show t n ≠ 0 by unfold t; positivity)
  have hm : Measurable (fun p ↦ weylShiftCorrection (q p.1) (f p.2) (m p) p.1 p.2) := by
    refine measurable_of_tendsto_metrizable
      (f := fun n p ↦ (t n)⁻¹ • (g p (t n) - g p 0))
      (fun n ↦ (measurable_const (a := (t n)⁻¹)).smul ((hg (t n)).sub (hg 0))) ?_
    apply tendsto_pi_nhds.mpr
    intro p
    have hlimit := (hderiv p).tendsto_slope.comp ht
    change Filter.Tendsto (fun n ↦ slope (g p) 0 (t n)) Filter.atTop _ at hlimit
    simpa only [slope_def_module, sub_zero] using hlimit
  convert (hg 1).sub ((hg 0).add hm) using 1
  funext p
  simp only [g, m, weylPairRemainderAmplitude, weylComposeAmplitude, weylPairTaylorAmplitude,
    one_smul, zero_smul, add_zero, neg_smul, sub_eq_add_neg, Pi.add_apply, Pi.neg_apply]

private theorem integrable_weyl_midpoint_remainder {μ ν : Measure Space}
    {q f : Space → Space → ℂ} {v : Space → ℂ} {r j k D : ℝ}
    (hq : WeylAmplitudeBounds q j) (hf : WeylAmplitudeBounds f k)
    (hj : j ∈ Set.Icc (-2 : ℝ) 3) (hk : k ∈ Set.Icc (-2 : ℝ) 3)
    (hμ : Integrable (weylPairMoment r (j + k - 2)) μ)
    (hν : Integrable (weylPairMoment r (j + k - 2)) ν)
    (hv : Measurable v) (hvD : ∀ y, ‖v y‖ ≤ D) (x : Space) :
    Integrable (fun p : Space × Space ↦ weylPairRemainderAmplitude q f p
      (x - (1 / 2 : ℝ) • (p.1 + p.2)) * v (x - (p.1 + p.2))) (μ.prod ν) := by
  let m := j + k - 2
  let C := (hq.C₂ * hf.C₀ + hq.C₀ * hf.C₂) / 8 + hq.C₁ * hf.C₁ / 4
  have hC : 0 ≤ C := by
    have h := (norm_nonneg _).trans (norm_weyl_pair_remainder_amplitude_le hq hf hj hk (0, 0) x)
    have hp : 0 < ((2 * japaneseBracket (0 : Space)) ^ (6 : ℕ) *
        (2 * japaneseBracket (0 : Space)) ^ (6 : ℕ)) := by positivity [japaneseBracket_pos (0 : Space)]
    exact nonneg_of_mul_nonneg_left
      (nonneg_of_mul_nonneg_left h (Real.rpow_pos_of_pos (japaneseBracket_pos x) m)) hp
  have hD : 0 ≤ D := (norm_nonneg _).trans (hvD x)
  have hvm : Measurable (fun p : Space × Space ↦ v (x - (p.1 + p.2))) := by
    apply hv.comp
    fun_prop
  refine ((hμ.mul_prod hν).const_mul (C * japaneseBracket x ^ m * D)).mono'
    ((measurable_weyl_midpoint_remainder hq hf x).mul hvm).aestronglyMeasurable
    (.of_forall fun p ↦ ?_)
  let A := 2 * japaneseBracket p.1
  let B := 2 * japaneseBracket p.2
  have hA : 0 < A := by dsimp [A]; positivity [japaneseBracket_pos p.1]
  have hB : 0 < B := by dsimp [B]; positivity [japaneseBracket_pos p.2]
  have hAB : 2 * japaneseBracket (p.1 + p.2) ≤ A * B := by
    calc
      _ ≤ 2 * ((2 * japaneseBracket p.2) * japaneseBracket p.1) :=
        mul_le_mul_of_nonneg_left (japaneseBracket_add_le_mul _ _) (by norm_num)
      _ = _ := by dsimp [A, B]; ring
  have hmid :
      japaneseBracket (x - (1 / 2 : ℝ) • (p.1 + p.2)) ^ m ≤
        (A ^ |m| * B ^ |m|) * japaneseBracket x ^ m := by
    rw [← Real.mul_rpow hA.le hB.le]
    exact (by
      simpa only [neg_smul, ← sub_eq_add_neg] using
        japaneseBracket_add_smul_rpow_le x (p.1 + p.2) (s := -(1 / 2 : ℝ)) (by norm_num) m
      : _ ≤ (2 * japaneseBracket (p.1 + p.2)) ^ |m| * japaneseBracket x ^ m).trans
      (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity [japaneseBracket_pos (p.1 + p.2)]) hAB (abs_nonneg m))
        (Real.rpow_nonneg (japaneseBracket_pos x).le m))
  have h₁ : A ^ (6 + |m|) ≤ A ^ (6 + |r - m| + |m|) :=
    Real.rpow_le_rpow_of_exponent_le ((le_add_of_nonneg_right (norm_nonneg p.1)).trans
      (by dsimp [A]; simpa only [two_mul] using
        add_le_add (one_le_japaneseBracket p.1) (norm_le_japaneseBracket p.1)))
      (by linarith only [abs_nonneg (r - m)])
  have h₂ : B ^ (6 + |m|) ≤ B ^ (6 + |r - m| + |m|) :=
    Real.rpow_le_rpow_of_exponent_le ((le_add_of_nonneg_right (norm_nonneg p.2)).trans
      (by dsimp [B]; simpa only [two_mul] using
        add_le_add (one_le_japaneseBracket p.2) (norm_le_japaneseBracket p.2)))
      (by linarith only [abs_nonneg (r - m)])
  have hx : 0 ≤ japaneseBracket x ^ m := Real.rpow_nonneg (japaneseBracket_pos x).le _
  have hcoef : 0 ≤ C * (A ^ (6 : ℕ) * B ^ (6 : ℕ)) :=
    mul_nonneg hC (mul_nonneg (pow_nonneg hA.le _) (pow_nonneg hB.le _))
  have hweight : 0 ≤ (A ^ |m| * B ^ |m|) * japaneseBracket x ^ m :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg hB.le _)) hx
  rw [norm_mul]
  calc
    _ ≤ C * (A ^ (6 : ℕ) * B ^ (6 : ℕ)) *
        ((A ^ |m| * B ^ |m|) * japaneseBracket x ^ m) * D :=
      mul_le_mul ((norm_weyl_pair_remainder_amplitude_le hq hf hj hk _ _).trans
        (mul_le_mul_of_nonneg_left hmid hcoef)) (hvD _) (norm_nonneg _) (mul_nonneg hcoef hweight)
    _ = (C * japaneseBracket x ^ m * D) * (A ^ (6 + |m|) * B ^ (6 + |m|)) := by
      rw [Real.rpow_add hA, Real.rpow_add hB,
        show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂
      (Real.rpow_nonneg hB.le _) (Real.rpow_nonneg hA.le _)) (mul_nonneg (mul_nonneg hC hx) hD)

private theorem integrable_weyl_taylor_of_integrable
    {σ : Measure (Space × Space)} (q f : Space → Space → ℂ) (v : Space → ℂ) (x : Space)
    (he : Integrable (fun p : Space × Space ↦ weylComposeAmplitude q f p.1 p.2
      (x - (1 / 2 : ℝ) • (p.1 + p.2)) * v (x - (p.1 + p.2))) σ)
    (hr : Integrable (fun p : Space × Space ↦ weylPairRemainderAmplitude q f p
      (x - (1 / 2 : ℝ) • (p.1 + p.2)) * v (x - (p.1 + p.2))) σ) :
    Integrable (fun p : Space × Space ↦ weylPairTaylorAmplitude q f p
      (x - (1 / 2 : ℝ) • (p.1 + p.2)) * v (x - (p.1 + p.2))) σ := by
  refine (he.sub hr).congr (.of_forall fun p ↦ ?_)
  simp only [Pi.sub_apply, weylPairRemainderAmplitude, ← sub_mul, sub_sub_cancel]

/-- On continuous compact Fourier tests the scalar commutator has leading term
`Op({q,f}/i)` in Fourier coordinates. For `m = j+k-2`, the remainder maps
`H^r` to `H^(r-m)` with twice the common quadratic composition bound. The
expansion holds at every output frequency. -/
theorem weyl_fourier_commutator_expansion {μ ν : Measure Space}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {q f : Space → Space → ℂ} {v : Space → ℂ} {j k : ℝ} (r : ℝ)
    (hq : WeylAmplitudeBounds q j) (hf : WeylAmplitudeBounds f k)
    (hj : j ∈ Set.Icc (-2 : ℝ) 3) (hk : k ∈ Set.Icc (-2 : ℝ) 3)
    (hμ : Integrable (weylPairMoment r (j + k - 2)) μ)
    (hν : Integrable (weylPairMoment r (j + k - 2)) ν)
    (hv : Continuous v) (hvs : HasCompactSupport v) :
    (∀ x : Space,
      weylFourierOp μ q (weylFourierOp ν f v) x - weylFourierOp ν f (weylFourierOp μ q v) x =
        weylPairIntegral μ ν (fun p y ↦ weylPairPoissonAmplitude q f p y / Complex.I) v x +
          weylCommutatorRemainder μ ν q f v x) ∧
    MemLp (fun x ↦ japaneseBracket x ^ (r - (j + k - 2)) •
      weylCommutatorRemainder μ ν q f v x) 2 volume ∧
    lpNorm (fun x ↦ japaneseBracket x ^ (r - (j + k - 2)) •
      weylCommutatorRemainder μ ν q f v x) 2 volume ≤
      (2 * (((hq.C₂ * hf.C₀ + hq.C₀ * hf.C₂) / 8 + hq.C₁ * hf.C₁ / 4) *
        ((∫ z, weylPairMoment r (j + k - 2) z ∂μ) *
          (∫ z, weylPairMoment r (j + k - 2) z ∂ν)))) *
        lpNorm (fun x ↦ japaneseBracket x ^ r • v x) 2 volume := by
  obtain ⟨D, hD⟩ := hv.bounded_above_of_compact_support hvs
  have hvi : MemLp (fun x ↦ japaneseBracket x ^ r • v x) 2 volume :=
    ((continuous_japaneseBracket_rpow r).smul hv).memLp_of_hasCompactSupport hvs.smul_left
  obtain ⟨_, hLp, hnorm⟩ := memLp_weyl_pair_remainder r hq hf hj hk hμ hν hv.measurable hvi
  have horder : k + j - 2 = j + k - 2 := by rw [add_comm k j]
  obtain ⟨_, hLp', hnorm'⟩ := memLp_weyl_pair_remainder r hf hq hk hj
    (horder.symm ▸ hν) (horder.symm ▸ hμ) hv.measurable hvi
  rw [horder] at hLp' hnorm'
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have hr := integrable_weyl_midpoint_remainder hq hf hj hk hμ hν hv.measurable hD x
    have hr' := integrable_weyl_midpoint_remainder hf hq hk hj
      (horder.symm ▸ hν) (horder.symm ▸ hμ) hv.measurable hD x
    have ht := integrable_weyl_taylor_of_integrable q f v x
      (integrable_weyl_compose_of_pair_moments hq hf hj.2 hk.2 hμ hν hv.measurable hD x) hr
    have ht' := integrable_weyl_taylor_of_integrable f q v x
      (integrable_weyl_compose_of_pair_moments hf hq hk.2 hj.2
        (horder.symm ▸ hν) (horder.symm ▸ hμ) hv.measurable hD x) hr'
    have hswap := weyl_pair_integral_sub_swap (weylPairTaylorAmplitude q f)
      (weylPairTaylorAmplitude f q) v x ht ht'
    simp_rw [(weyl_pair_taylor_sub_swap q f _ _).2] at hswap
    rw [weyl_fourier_op_comp_eq_pair_taylor_add_remainder r hq hf hj hk hμ hν hv.measurable hvs hD,
      weyl_fourier_op_comp_eq_pair_taylor_add_remainder r hf hq hk hj
        (horder.symm ▸ hν) (horder.symm ▸ hμ) hv.measurable hvs hD,
      ← hswap, weylCommutatorRemainder]
    ring
  · simp only [weylCommutatorRemainder, smul_sub]
    exact hLp.sub hLp'
  · simp only [weylCommutatorRemainder, smul_sub]
    refine (lpNorm_sub_le hLp (by norm_num : 1 ≤ (2 : ℝ≥0∞))).trans ?_
    exact (add_le_add hnorm hnorm').trans_eq (by ring)

end NLW

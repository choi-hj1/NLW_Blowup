module

public import NLW.Acoustic.SeedTorusSobolevJets
public import NLW.Acoustic.SeedJoinedTrialIteration
public import Mathlib.Analysis.Fourier.AddCircleMulti

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Square-integral control of seed torus jets

Parseval and three derivatives in the coordinate directions control the
pointwise values of periodized seed fields on the five-dimensional torus.
The native ball and shell weights control local chart integrals, and the seed
coefficient increments are bounded along the amplitude segment.
-/

public section

open Filter MeasureTheory Set UnitAddTorus
open scoped ENNReal NNReal BigOperators Topology

namespace NLW

noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Translation by a real parameter in a single torus coordinate. -/
@[expose] def seedCircleShift {d : Type*} [DecidableEq d] (i : d) (s : ℝ) :
    UnitAddTorus d := Pi.single i (s : UnitAddCircle)

private theorem mFourier_seedCircleShift {d : Type*} [Fintype d] [DecidableEq d]
    (k : d → ℤ) (i : d) (s : ℝ) :
    mFourier k (seedCircleShift i s) = AddCircle.fourier (k i) (s : UnitAddCircle) := by
  change (∏ j : d, AddCircle.fourier (k j) ((Pi.single i (s : UnitAddCircle) : UnitAddTorus d) j)) = _
  rw [Finset.prod_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, AddCircle.fourier_eval_zero]
  · simp

/-- Differentiation along a coordinate circle multiplies its Fourier coefficient
by the corresponding frequency. The derivative is taken on the real lift of that circle. -/
theorem mFourierCoeff_seed_circle_derivative {d : Type*} [Fintype d] [DecidableEq d]
    (f g : C(UnitAddTorus d, ℂ)) (i : d)
    (hd : ∀ x s, HasDerivAt (fun t : ℝ => f (x + seedCircleShift i t))
      (g (x + seedCircleShift i s)) s) (k : d → ℤ) :
    mFourierCoeff g k = (2 * (Real.pi : ℂ) * Complex.I * (k i : ℂ)) * mFourierCoeff f k := by
  let A : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (k i : ℂ)
  let H (x : UnitAddTorus d) : ℂ := mFourier (-k) x * f x
  let D (x : UnitAddTorus d) : ℂ := mFourier (-k) x * g x - A * H x
  have hH : Continuous H := (mFourier (-k)).continuous.mul f.continuous
  have hD : Continuous D :=
    ((mFourier (-k)).continuous.mul g.continuous).sub (continuous_const.mul hH)
  have hc (s : ℝ) : Continuous (fun x : UnitAddTorus d => x + seedCircleShift i s) :=
    continuous_id.add continuous_const
  have hdiff (x : UnitAddTorus d) (s : ℝ) :
      HasDerivAt (fun t : ℝ => H (x + seedCircleShift i t)) (D (x + seedCircleShift i s)) s := by
    have he (t : ℝ) : mFourier (-k) (x + seedCircleShift i t) =
        mFourier (-k) x * AddCircle.fourier (-(k i)) (t : UnitAddCircle) := by
      have hadd (u v : UnitAddTorus d) :
          mFourier (-k) (u + v) = mFourier (-k) u * mFourier (-k) v := by
        simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, AddCircle.fourier_apply,
          zsmul_add, AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]
      rw [hadd, mFourier_seedCircleShift]
      rfl
    have hm := (AddCircle.hasDerivAt_fourier_neg 1 (k i) s).const_mul (mFourier (-k) x)
    have hh := hm.mul (hd x s)
    refine (hh.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · exact congrArg (fun a => a * f (x + seedCircleShift i t)) (he t)
    · dsimp only [D, H, A]
      rw [he]
      push_cast
      ring
  obtain ⟨B, hB⟩ := (isCompact_univ.image hD.norm).bddAbove
  have hbd (x : UnitAddTorus d) : ‖D x‖ ≤ B :=
    hB ⟨x, mem_univ _, rfl⟩
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := (volume : Measure (UnitAddTorus d))) (x₀ := (0 : ℝ)) (s := univ)
      (F := fun s x => H (x + seedCircleShift i s))
      (F' := fun s x => D (x + seedCircleShift i s)) (bound := fun _ => B)
      univ_mem (Eventually.of_forall fun s => (hH.comp (hc s)).aestronglyMeasurable)
      ((hH.comp (hc 0)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((hD.comp (hc 0)).aestronglyMeasurable)
      (ae_of_all _ fun x s _ => hbd _) (integrable_const B)
      (ae_of_all _ fun x s _ => hdiff x s)).2
  have hintegral (s : ℝ) :
      (∫ x : UnitAddTorus d, H (x + seedCircleShift i s)) = ∫ x : UnitAddTorus d, H x :=
    integral_add_right_eq_self H (seedCircleShift i s)
  simp_rw [hintegral] at hder
  have hzero := hder.unique (hasDerivAt_const (0 : ℝ) (∫ x : UnitAddTorus d, H x))
  have hs : seedCircleShift i 0 = 0 := by simp [seedCircleShift]
  simp only [hs, add_zero] at hzero
  have hgint : Integrable (fun x => mFourier (-k) x * g x)
      (volume : Measure (UnitAddTorus d)) :=
    ((mFourier (-k)).continuous.mul g.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hHint : Integrable H (volume : Measure (UnitAddTorus d)) :=
    hH.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ x, mFourier (-k) x * g x - A * H x) = 0 at hzero
  rw [integral_sub hgint (hHint.const_mul A), integral_const_mul, sub_eq_zero] at hzero
  exact hzero

private theorem hasSum_sq_seed_continuous_mFourierCoeff {d : Type*} [Fintype d]
    (f : C(UnitAddTorus d, ℂ)) :
    HasSum (fun k : d → ℤ => ‖mFourierCoeff f k‖ ^ 2)
      (∫ x : UnitAddTorus d, ‖f x‖ ^ 2) := by
  have h := hasSum_sq_mFourierCoeff (f.toLp 2 volume ℂ)
  simp only [mFourierCoeff_toLp] at h
  have he : (∫ x, ‖(f.toLp 2 volume ℂ) x‖ ^ 2) =
      ∫ x : UnitAddTorus d, ‖f x‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume f] with x hx
    rw [hx]
  rwa [he] at h


private theorem seed_frequency_square_le {d : Type*} [Fintype d] [Nonempty d]
    (k : d → ℤ) (a : ℂ) (b : d → ℂ)
    (hb : ∀ i, ‖k i‖ ^ 3 * ‖a‖ ≤ ‖b i‖) :
    ((1 + ‖k‖) ^ 3 * ‖a‖) ^ 2 ≤ 64 * (‖a‖ ^ 2 + ∑ i, ‖b i‖ ^ 2) := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset d)
    Finset.univ_nonempty (fun j => ‖k j‖₊)
  have he : ‖k‖ = ‖k i‖ := by
    rw [Pi.norm_def, hi]
    rfl
  have hsum : ‖b i‖ ^ 2 ≤ ∑ j, ‖b j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖b j‖) (Finset.mem_univ i)
  by_cases h : ‖k‖ ≤ 1
  · have hh : (1 + ‖k‖) ^ 3 * ‖a‖ ≤ 8 * ‖a‖ := by
      calc
        _ ≤ (2 : ℝ) ^ 3 * ‖a‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact pow_le_pow_left₀ (by positivity) (by linarith only [h]) 3
        _ = _ := by norm_num
    calc
      _ ≤ (8 * ‖a‖) ^ 2 := pow_le_pow_left₀ (by positivity) hh 2
      _ ≤ _ := by
        rw [mul_pow]
        norm_num
        exact Finset.sum_nonneg fun j _ => sq_nonneg ‖b j‖
  · have hh : (1 + ‖k‖) ^ 3 * ‖a‖ ≤ 8 * ‖b i‖ := by
      calc
        _ ≤ (2 * ‖k‖) ^ 3 * ‖a‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact pow_le_pow_left₀ (by positivity) (by linarith only [lt_of_not_ge h]) 3
        _ = 8 * (‖k i‖ ^ 3 * ‖a‖) := by rw [he]; ring
        _ ≤ _ := by gcongr; exact hb i
    calc
      _ ≤ (8 * ‖b i‖) ^ 2 := pow_le_pow_left₀ (by positivity) hh 2
      _ ≤ _ := by
        rw [mul_pow]
        norm_num
        exact hsum.trans (le_add_of_nonneg_left (sq_nonneg ‖a‖))

private theorem seed_three_circle_coeff_bound {d : Type*} [Fintype d] [DecidableEq d]
    (f : C(UnitAddTorus d, ℂ)) (g : d → Fin 3 → C(UnitAddTorus d, ℂ))
    (hd₀ : ∀ i x s, HasDerivAt (fun t : ℝ => f (x + seedCircleShift i t))
      (g i 0 (x + seedCircleShift i s)) s)
    (hd : ∀ i (j : Fin 2) x s,
      HasDerivAt (fun t : ℝ => g i j.castSucc (x + seedCircleShift i t))
        (g i j.succ (x + seedCircleShift i s)) s)
    (k : d → ℤ) (i : d) :
    ‖k i‖ ^ 3 * ‖mFourierCoeff f k‖ ≤ ‖mFourierCoeff (g i 2) k‖ := by
  let A : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (k i : ℂ)
  have h₀ : mFourierCoeff (g i 0) k = A * mFourierCoeff f k :=
    mFourierCoeff_seed_circle_derivative f _ i (hd₀ i) k
  have h₁ : mFourierCoeff (g i 1) k = A * mFourierCoeff (g i 0) k :=
    mFourierCoeff_seed_circle_derivative _ _ i (hd i 0) k
  have h₂ : mFourierCoeff (g i 2) k = A * mFourierCoeff (g i 1) k :=
    mFourierCoeff_seed_circle_derivative _ _ i (hd i 1) k
  have hA : ‖k i‖ ≤ ‖A‖ := by
    dsimp only [A]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Complex.norm_intCast, Int.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le]
    simp only [show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact le_mul_of_one_le_left (abs_nonneg _) (by linarith only [Real.two_le_pi])
  have he : mFourierCoeff (g i 2) k = A ^ 3 * mFourierCoeff f k := by
    rw [h₂, h₁, h₀]
    ring
  rw [he, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hA 3) (norm_nonneg _)

/-- A five-variable periodic field is bounded pointwise by the square integrals of
its value and its five pure third derivatives. The hypotheses specify only classical
derivatives along the real lifts of the coordinate circles. -/
theorem norm_seed_torus_le_three_circle_derivatives
    {d : Type*} [Fintype d] [DecidableEq d] (e : d ≃ Fin 5)
    (f : C(UnitAddTorus d, ℂ)) (g : d → Fin 3 → C(UnitAddTorus d, ℂ))
    (hd₀ : ∀ i x s, HasDerivAt (fun t : ℝ => f (x + seedCircleShift i t))
      (g i 0 (x + seedCircleShift i s)) s)
    (hd : ∀ i (j : Fin 2) x s,
      HasDerivAt (fun t : ℝ => g i j.castSucc (x + seedCircleShift i t))
        (g i j.succ (x + seedCircleShift i s)) s)
    (x : UnitAddTorus d) :
    ‖f x‖ ≤
      Real.sqrt (∑' k : Fin 5 → ℤ, ((1 + ‖k‖) ^ (6 : ℕ))⁻¹) *
        Real.sqrt (64 * ((∫ y : UnitAddTorus d, ‖f y‖ ^ 2) +
          ∑ i : d, ∫ y : UnitAddTorus d, ‖g i 2 y‖ ^ 2)) := by
  let : Nonempty d := ⟨e.symm 0⟩
  let E := IsometryEquiv.piCongrLeft' (Y := fun _ : Fin 5 => ℤ) e.symm
  have hE (k : Fin 5 → ℤ) : ‖E k‖ = ‖k‖ := by
    have h := E.isometry.dist_eq k 0
    have hzero : E 0 = 0 := rfl
    simpa only [hzero, dist_zero_right] using h
  let a := mFourierCoeff f
  let b (i : d) := mFourierCoeff (g i 2)
  let p (k : d → ℤ) := ((1 + ‖k‖) ^ 3 * ‖a k‖) ^ 2
  let q (k : d → ℤ) := 64 * (‖a k‖ ^ 2 + ∑ i, ‖b i k‖ ^ 2)
  have hs : HasSum (fun k => ∑ i : d, ‖b i k‖ ^ 2)
      (∑ i : d, ∫ y : UnitAddTorus d, ‖g i 2 y‖ ^ 2) := by
    simpa only [Finset.sum_apply] using
      (hasSum_sum (s := Finset.univ) fun i _ => hasSum_sq_seed_continuous_mFourierCoeff
        (g i 2))
  have hq : HasSum q (64 * ((∫ y : UnitAddTorus d, ‖f y‖ ^ 2) +
      ∑ i : d, ∫ y : UnitAddTorus d, ‖g i 2 y‖ ^ 2)) :=
    ((hasSum_sq_seed_continuous_mFourierCoeff f).add hs).mul_left 64
  have hpq (k : d → ℤ) : p k ≤ q k :=
    seed_frequency_square_le k (a k) (fun i => b i k)
      (seed_three_circle_coeff_bound f g hd₀ hd k)
  have hp : Summable p :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hpq hq.summable
  have hp' : Summable (fun k : Fin 5 → ℤ => ((1 + ‖k‖) ^ 3 * ‖a (E k)‖) ^ 2) := by
    have h := E.toEquiv.summable_iff.mpr hp
    change Summable (fun k => ((1 + ‖E k‖) ^ 3 * ‖a (E k)‖) ^ 2) at h
    simpa only [hE] using h
  obtain ⟨ha, hbound⟩ := seed_frequency_l1_le_three_spare hp'
  have ha' : Summable (fun k => ‖a k‖) := E.toEquiv.summable_iff.mp ha
  have hseries := hasSum_mFourier_series_apply_of_summable ha'.of_norm x
  have hnorm (k : d → ℤ) : ‖a k • mFourier k x‖ ≤ ‖a k‖ := by
    rw [norm_smul]
    apply mul_le_of_le_one_right (norm_nonneg _)
    exact ((mFourier k).norm_coe_le_norm x).trans_eq (mFourier_norm (n := k))
  have hsn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm ha'
  calc
    ‖f x‖ ≤ ∑' k, ‖a k • mFourier k x‖ := hseries.tsum_eq ▸ norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' k, ‖a k‖ := hsn.tsum_le_tsum hnorm ha'
    _ ≤ _ := by
      rw [← E.toEquiv.tsum_eq (fun k : d → ℤ => ‖a k‖)]
      refine hbound.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
      have heq : (∑' k : Fin 5 → ℤ, ((1 + ‖k‖) ^ 3 * ‖a (E k)‖) ^ 2) = ∑' k, p k := by
        have h := E.toEquiv.tsum_eq p
        change (∑' k : Fin 5 → ℤ, ((1 + ‖E k‖) ^ 3 * ‖a (E k)‖) ^ 2) = ∑' k, p k at h
        simpa only [hE] using h
      rw [heq, ← hq.tsum_eq]
      exact hp.tsum_le_tsum hpq hq.summable


/-- The chart quotient takes the three spatial coordinates modulo one and keeps
the two existing angle coordinates. -/
@[expose] def seedChartQuotient (z : (Fin 3 → ℝ) × UnitAddTorus (Fin 2)) :
    UnitAddTorus (Fin 3 ⊕ Fin 2) :=
  Sum.elim (fun i => (z.1 i : UnitAddCircle)) z.2

/-- The real coordinate flow on the spatial chart and its two angle circles. -/
@[expose] def seedChartShift (i : Fin 3 ⊕ Fin 2) (s : ℝ)
    (z : (Fin 3 → ℝ) × UnitAddTorus (Fin 2)) :
    (Fin 3 → ℝ) × UnitAddTorus (Fin 2) :=
  i.elim (fun j => (z.1 + Pi.single j s, z.2))
    (fun j => (z.1, z.2 + seedCircleShift j s))

private theorem seedChartQuotient_shift (i : Fin 3 ⊕ Fin 2) (s : ℝ)
    (z : (Fin 3 → ℝ) × UnitAddTorus (Fin 2)) :
    seedChartQuotient (seedChartShift i s z) =
      seedChartQuotient z + seedCircleShift i s := by
  ext j
  cases i <;> cases j <;>
    simp only [seedChartQuotient, seedChartShift, Sum.elim_inl, Sum.elim_inr, seedCircleShift,
      Pi.add_apply, Pi.single_apply, QuotientAddGroup.mk_add] <;>
    split_ifs <;> simp_all

private theorem seed_circleShift_add {d : Type*} [DecidableEq d] (i : d) (s t : ℝ) :
    seedCircleShift i (s + t) = seedCircleShift i s + seedCircleShift i t := by
  simp only [seedCircleShift, QuotientAddGroup.mk_add, ← Pi.single_add]

private theorem seed_periodization_circle_derivative
    {f g : (Fin 3 → ℝ) × UnitAddTorus (Fin 2) → ℂ}
    {F G : C(UnitAddTorus (Fin 3 ⊕ Fin 2), ℂ)}
    (hF : ∀ x θ, (∀ i, x i ∈ Icc (0 : ℝ) 1) → F (seedChartQuotient (x, θ)) = f (x, θ))
    (hG : ∀ x θ, (∀ i, x i ∈ Icc (0 : ℝ) 1) → G (seedChartQuotient (x, θ)) = g (x, θ))
    {η : ℝ} (hη : 0 < η)
    (hz : ∀ x θ i, x i < η ∨ 1 - η < x i → f (x, θ) = 0 ∧ g (x, θ) = 0)
    (i : Fin 3 ⊕ Fin 2)
    (hd : ∀ z, HasDerivAt (fun t : ℝ => f (seedChartShift i t z)) (g z) 0)
    (u : UnitAddTorus (Fin 3 ⊕ Fin 2)) (s : ℝ) :
    HasDerivAt (fun t : ℝ => F (u + seedCircleShift i t)) (G (u + seedCircleShift i s)) s := by
  have hlocal (v : UnitAddTorus (Fin 3 ⊕ Fin 2)) :
      HasDerivAt (fun t : ℝ => F (v + seedCircleShift i t)) (G v) 0 := by
    let x (j : Fin 3) := (AddCircle.equivIco (1 : ℝ) 0 (v (.inl j))).val
    let θ (j : Fin 2) := v (.inr j)
    have hx (j : Fin 3) : x j ∈ Ico (0 : ℝ) 1 := by
      simpa only [zero_add] using (AddCircle.equivIco (1 : ℝ) 0 (v (.inl j))).property
    have hxc (j : Fin 3) : x j ∈ Icc (0 : ℝ) 1 := ⟨(hx j).1, (hx j).2.le⟩
    have hrep : seedChartQuotient (x, θ) = v := by
      funext j
      cases j with
      | inl j => exact AddCircle.coe_equivIco
      | inr j => rfl
    cases i with
    | inr j =>
      rw [← hrep, hG x θ hxc]
      apply (hd (x, θ)).congr_of_eventuallyEq
      apply Eventually.of_forall
      intro t
      dsimp only
      rw [← seedChartQuotient_shift]
      exact hF x _ hxc
    | inl j =>
      by_cases hj : x j = 0
      · have hGzero : G v = 0 := by
          rw [← hrep, hG x θ hxc]
          exact (hz x θ j (Or.inl (hj.symm ▸ hη))).2
        rw [hGzero]
        apply (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hη (by norm_num : (0 : ℝ) < 1))] with t ht
        have hsmall : |t| < min η 1 := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht
        let r := if 0 ≤ t then t else t + 1
        have hr : r ∈ Icc (0 : ℝ) 1 := by
          have hb := abs_lt.mp (hsmall.trans_le (min_le_right _ _))
          dsimp only [r]
          split_ifs <;> constructor <;> linarith
        have hnear : r < η ∨ 1 - η < r := by
          have hb := abs_lt.mp (hsmall.trans_le (min_le_left _ _))
          dsimp only [r]
          split_ifs
          · exact Or.inl hb.2
          · exact Or.inr (by linarith)
        have hcast : (r : UnitAddCircle) = (t : UnitAddCircle) := by
          dsimp only [r]
          split_ifs
          · rfl
          · exact AddCircle.coe_add_period 1 t
        let y := Function.update x j r
        have hy (k : Fin 3) : y k ∈ Icc (0 : ℝ) 1 := by
          by_cases hk : k = j
          · subst k
            simpa only [y, Function.update_self] using hr
          · simpa only [y, Function.update_of_ne hk] using hxc k
        have hq : seedChartQuotient (y, θ) = v + seedCircleShift (.inl j) t := by
          rw [← hrep]
          funext k
          cases k with
          | inl k =>
            by_cases hk : k = j
            · subst k
              simp [y, seedChartQuotient, seedCircleShift, hj, hcast]
            · simp [y, seedChartQuotient, seedCircleShift, hk]
          | inr k => simp [seedChartQuotient, seedCircleShift]
        change F (v + seedCircleShift (.inl j) t) = 0
        rw [← hq, hF _ _ hy]
        exact (hz y θ j (by simpa only [y, Function.update_self] using hnear)).1
      · have hpos : 0 < x j := lt_of_le_of_ne (hx j).1 (Ne.symm hj)
        rw [← hrep, hG x θ hxc]
        apply (hd (x, θ)).congr_of_eventuallyEq
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hpos (sub_pos.mpr (hx j).2))] with t ht
        have ht' : |t| < min (x j) (1 - x j) := by
          simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht
        rw [← seedChartQuotient_shift]
        apply hF
        intro k
        by_cases hk : k = j
        · subst k
          have ha := abs_lt.mp (ht'.trans_le (min_le_left _ _))
          have hb := abs_lt.mp (ht'.trans_le (min_le_right _ _))
          change (x j + (Pi.single j t : Fin 3 → ℝ) j) ∈ Icc (0 : ℝ) 1
          rw [Pi.single_eq_same]
          exact ⟨by linarith, by linarith⟩
        · change (x k + (Pi.single j t : Fin 3 → ℝ) k) ∈ Icc (0 : ℝ) 1
          rw [Pi.single_eq_of_ne hk, add_zero]
          exact hxc k
  have hsub : HasDerivAt (fun t : ℝ => t - s) 1 s := (hasDerivAt_id' s).sub_const s
  have h := (hlocal (u + seedCircleShift i s)).scomp_of_eq s hsub (sub_self s).symm
  rw [one_smul] at h
  convert h using 1
  funext t
  dsimp only [Function.comp_apply]
  rw [add_assoc, ← seed_circleShift_add, add_sub_cancel]

/-- The square integral on the complete unit cell, in three spatial coordinates
and real representatives of the two angle circles. -/
@[expose] def seedChartSquareIntegral
    (f : (Fin 3 → ℝ) × UnitAddTorus (Fin 2) → ℂ) : ℝ :=
  ∫ x : (Fin 3 ⊕ Fin 2 → ℝ) in {x | ∀ i, x i ∈ Ioc (0 : ℝ) 1},
    ‖f (fun i => x (.inl i), fun j => (x (.inr j) : UnitAddCircle))‖ ^ 2

private theorem seed_periodization_square_integral
    {f : (Fin 3 → ℝ) × UnitAddTorus (Fin 2) → ℂ}
    {F : C(UnitAddTorus (Fin 3 ⊕ Fin 2), ℂ)}
    (hF : ∀ x θ, (∀ i, x i ∈ Icc (0 : ℝ) 1) → F (seedChartQuotient (x, θ)) = f (x, θ)) :
    (∫ x : UnitAddTorus (Fin 3 ⊕ Fin 2), ‖F x‖ ^ 2) = seedChartSquareIntegral f := by
  rw [UnitAddTorus.integral_preimage _ (fun _ => 0)]
  unfold seedChartSquareIntegral
  simp only [zero_add]
  apply setIntegral_congr_fun (MeasurableSet.univ_pi' fun _ => measurableSet_Ioc)
  intro x hx
  have hcell (i : Fin 3) : x (.inl i) ∈ Icc (0 : ℝ) 1 :=
    Ioc_subset_Icc_self (hx (.inl i))
  have he : seedChartQuotient (fun i => x (.inl i), fun j => (x (.inr j) : UnitAddCircle)) =
      fun i => (x i : UnitAddCircle) := by
    funext i
    cases i <;> rfl
  dsimp only
  rw [← he, hF _ _ hcell]

/-- A localized spatial chart field has its supremum controlled by square integrals
of its value and the pure third derivatives in all three spatial and both angle directions.
The collar condition allows the chart field and its differentiated fields to be periodized. -/
theorem norm_seed_localized_chart_le_three_derivatives
    (f : (Fin 3 → ℝ) × UnitAddTorus (Fin 2) → ℂ)
    (g : (Fin 3 ⊕ Fin 2) → Fin 3 → (Fin 3 → ℝ) × UnitAddTorus (Fin 2) → ℂ)
    (hf : Continuous f) (hg : ∀ i j, Continuous (g i j))
    {η : ℝ} (hη : 0 < η)
    (hz : ∀ x θ j, x j < η ∨ 1 - η < x j →
      f (x, θ) = 0 ∧ ∀ i k, g i k (x, θ) = 0)
    (hd₀ : ∀ i z, HasDerivAt (fun t : ℝ => f (seedChartShift i t z)) (g i 0 z) 0)
    (hd : ∀ i (j : Fin 2) z,
      HasDerivAt (fun t : ℝ => g i j.castSucc (seedChartShift i t z)) (g i j.succ z) 0)
    (x : Fin 3 → ℝ) (θ : UnitAddTorus (Fin 2)) (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1) :
    ‖f (x, θ)‖ ≤
      Real.sqrt (∑' k : Fin 5 → ℤ, ((1 + ‖k‖) ^ (6 : ℕ))⁻¹) *
        Real.sqrt (64 * (seedChartSquareIntegral f +
          ∑ i : Fin 3 ⊕ Fin 2, seedChartSquareIntegral (g i 2))) := by
  have hface {y : Fin 3 → ℝ} {j : Fin 3} (h : y j = 0 ∨ y j = 1) :
      y j < η ∨ 1 - η < y j := by
    rcases h with h | h
    · exact Or.inl (by rw [h]; exact hη)
    · exact Or.inr (by rw [h]; linarith)
  obtain ⟨F, hF⟩ := exists_seed_spatial_periodization hf
    (fun y φ j h => (hz y φ j (hface h)).1)
  choose G hG using fun i j => exists_seed_spatial_periodization (hg i j)
    (fun y φ l h => (hz y φ l (hface h)).2 i j)
  have d₀ (i : Fin 3 ⊕ Fin 2) :=
    seed_periodization_circle_derivative hF (hG i 0) hη
      (fun y φ l h => ⟨(hz y φ l h).1, (hz y φ l h).2 i 0⟩) i (hd₀ i)
  have d₁ (i : Fin 3 ⊕ Fin 2) (j : Fin 2) :=
    seed_periodization_circle_derivative (hG i j.castSucc) (hG i j.succ) hη
      (fun y φ l h => ⟨(hz y φ l h).2 i j.castSucc, (hz y φ l h).2 i j.succ⟩) i (hd i j)
  have h := norm_seed_torus_le_three_circle_derivatives finSumFinEquiv F G d₀ d₁
    (seedChartQuotient (x, θ))
  have hval : F (seedChartQuotient (x, θ)) = f (x, θ) := hF x θ hx
  have hsum : (∑ i, ∫ y : UnitAddTorus (Fin 3 ⊕ Fin 2), ‖G i 2 y‖ ^ 2) =
      ∑ i, seedChartSquareIntegral (g i 2) :=
    Finset.sum_congr rfl fun i _ => seed_periodization_square_integral (hG i 2)
  rwa [hval, seed_periodization_square_integral hF, hsum] at h


/-- With the localization aimed at the chart center, the central ball weight is
one. The chart comparison therefore loses exactly the exponential of the
oscillation bound for the log weight. The auxiliary variable carries the angles. -/
theorem seed_lintegral_ball_le_center_weighted
    {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ)
    (ε : ℝ) (N : ℕ) {ψ : ℝ → ℝ} (hψ : ∀ s, 0 ≤ ψ s) (c : Space)
    {r B A : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hB : 0 ≤ B)
    (hscale : B * ((2 * r) * Real.cosh 2) ≤ A)
    (hd : ∀ y ∈ Metric.closedBall (0 : Space) (Real.sinh (2 * r)),
      DifferentiableAt ℝ (fun u => Real.log
        (hyperbolicBallRho ε N ψ (‖c‖⁻¹ • c) (joinedHyperboloidBoost u (-c)))) y)
    (hgrad : ∀ y ∈ Metric.closedBall (0 : Space) (Real.sinh (2 * r)),
      ‖fderiv ℝ (fun u => Real.log
        (hyperbolicBallRho ε N ψ (‖c‖⁻¹ • c) (joinedHyperboloidBoost u (-c)))) y‖ ≤ B)
    (g : Space × Θ → ℝ≥0∞) :
    (∫⁻ θ, ∫⁻ x in hyperbolicChartClosedBall c (2 * r), g (x, θ)
      ∂hyperbolicChartVolume ∂ν) ≤
      ENNReal.ofReal (Real.exp A) *
        (∫⁻ θ, ∫⁻ x in hyperbolicChartClosedBall c (2 * r),
          ENNReal.ofReal (hyperbolicBallRho ε N ψ (‖c‖⁻¹ • c) x) * g (x, θ)
          ∂hyperbolicChartVolume ∂ν) := by
  have h := seed_ball_lintegral_le_weighted ν ε N hψ (‖c‖⁻¹ • c) c hr hr1 hB hscale
    hd hgrad g
  have hc : hyperbolicBallRho ε N ψ (‖c‖⁻¹ • c) c = 1 := by
    simp [hyperbolicBallRho]
  rw [hc, mul_one] at h
  convert mul_le_mul_right h (ENNReal.ofReal (Real.exp A)) using 1
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos A).le, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]

/-- A scaled planar chart with both angle variables is controlled by the centered
physical shell weight. The loss is given explicitly in terms of the cap aperture. -/
theorem seed_lintegral_shell_le_center_weighted
    {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ)
    {ε ℓ α θ : ℝ} (N : ℕ) (hε : 0 ≤ ε) (hJ : 0 < radialOuterRadius ε ℓ α)
    (hθ : 0 ≤ θ) (hθπ : θ < Real.pi / 2) (p : UnitSphere)
    {g : Θ → UnitSphere → ℝ≥0∞} (hg : ∀ u, Measurable (g u)) :
    let J := radialOuterRadius ε ℓ α
    let ξc := radialXi α (ε ^ 2 * ℓ) (radialCut ε)
    let H := ε ^ N * Real.exp ((1 - ε ^ 3) * ξc)
    (∫⁻ u, ∫⁻ y in frameChartDisk (J * Real.sin θ), g u (frameChartDirection p J y) ∂volume ∂ν) ≤
      ENNReal.ofReal (1 + (H * θ) ^ 2) *
        (∫⁻ u, ∫⁻ w in physicalRoundDisk p J (J * Real.sin θ),
          ENNReal.ofReal (radialOuterRho ε ℓ α N p w) * g u w ∂physicalSphereArea J ∂ν) := by
  dsimp only
  let J := radialOuterRadius ε ℓ α
  let H := ε ^ N * Real.exp ((1 - ε ^ 3) * radialXi α (ε ^ 2 * ℓ) (radialCut ε))
  let a := 1 + (H * θ) ^ 2
  have ha : 0 < a := by dsimp only [a]; positivity
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro u
  have h := seed_lintegral_planar_le_weighted_outer_cap N hε hJ hθ hθπ p (hg u)
  change ENNReal.ofReal a⁻¹ * _ ≤ _ at h
  have he : ENNReal.ofReal a * ENNReal.ofReal a⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one]
  refine le_of_eq_of_le ?_ (mul_le_mul_right h (ENNReal.ofReal a))
  rw [← mul_assoc, he, one_mul]

/-- If the cap aperture times the weight frequency is bounded by a polynomial,
the square-integral loss is bounded by the same polynomial squared, plus one. -/
theorem seed_shell_square_loss_le {ε A C : ℝ} (N : ℕ) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hA : 0 ≤ A) (hbound : A ≤ C * ε⁻¹ ^ N) :
    1 + A ^ 2 ≤ (1 + C ^ 2) * ε⁻¹ ^ (2 * N) := by
  have hε' : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hε₁
  have hp : 1 ≤ ε⁻¹ ^ (2 * N) := one_le_pow₀ hε'
  have ha := pow_le_pow_left₀ hA hbound 2
  rw [mul_pow, ← pow_mul, mul_comm N 2] at ha
  calc
    _ ≤ ε⁻¹ ^ (2 * N) + C ^ 2 * ε⁻¹ ^ (2 * N) := add_le_add hp ha
    _ = _ := by ring


/-- A chart whose pushed-forward measure is bounded by (D^2) times a native
measure costs at most (D) in pulling back an (L^2) slot. -/
theorem lpNorm_seed_chart_pullback_le
    {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup E]
    {μ : Measure X} {ν : Measure Y} {T : X → Y} (hT : Measurable T)
    (u : Lp E 2 ν) {D : ℝ} (hD : 0 ≤ D)
    (hmeasure : Measure.map T μ ≤ ENNReal.ofReal (D ^ 2) • ν) :
    lpNorm (u ∘ T) 2 μ ≤ D * ‖u‖ := by
  let d : ℝ≥0 := ⟨D ^ 2, sq_nonneg D⟩
  have hd : (d : ℝ≥0∞) = ENNReal.ofReal (D ^ 2) :=
    ENNReal.ofReal_coe_nnreal.symm
  rw [← hd] at hmeasure
  have hm := MemLp.of_measure_le_smul ENNReal.coe_ne_top hmeasure (Lp.memLp u)
  have hfin := ((Lp.memLp u).smul_measure_nnreal (c := d)).eLpNorm_ne_top
  calc
    _ = lpNorm u 2 (Measure.map T μ) := by
      simp only [← toReal_eLpNorm,
        eLpNorm_map_measure hm.aestronglyMeasurable hT.aemeasurable]
    _ ≤ lpNorm u 2 ((d : ℝ≥0∞) • ν) :=
      ENNReal.toReal_mono hfin (eLpNorm_mono_measure u hmeasure)
    _ = _ := by
      change lpNorm u 2 (d • ν) = _
      rw [lpNorm_smul_measure_of_ne_top (by norm_num)]
      change (((d ^ (2 : ℝ≥0∞).toReal⁻¹ : ℝ≥0) : ℝ) * lpNorm u 2 ν) = _
      rw [NNReal.coe_rpow, ENNReal.toReal_ofNat, ← one_div, ← Real.sqrt_eq_rpow]
      change Real.sqrt (D ^ 2) * lpNorm u 2 ν = D * ‖u‖
      rw [Real.sqrt_sq hD, Lp.norm_def, toReal_eLpNorm]

/-- Pulling back a finite group of native derivative slots bounds their local
(H^m) square sum by the localized joined norm at the same center. A measure
comparison by (C^2arepsilon^{-2N}) costs (Carepsilon^{-N}). -/
theorem seed_chart_firstJet_square_sum_le_joinedCenterNorm
    {J K : Type*} [Fintype J] {X Y F : J → Type*}
    [∀ j, MeasurableSpace (X j)] [∀ j, MeasurableSpace (Y j)]
    [∀ j, NormedAddCommGroup (F j)] [∀ j, InnerProductSpace ℝ (F j)]
    {μ : (j : J) → Measure (X j)} {ν : K → (j : J) → Measure (X j)}
    (reweight : (c : K) → (j : J) → Lp (F j) 2 (μ j) →L[ℝ] Lp (F j) 2 (ν c j))
    (c : K) (u : SeedJoinedSlots F μ)
    (σ : (j : J) → Measure (Y j)) (T : (j : J) → Y j → X j)
    (hT : ∀ j, Measurable (T j)) {C ε : ℝ} (N : ℕ) (hC : 0 ≤ C) (hε : 0 < ε)
    (hmeasure : ∀ j, Measure.map (T j) (σ j) ≤
      ENNReal.ofReal ((C * ε⁻¹ ^ N) ^ 2) • ν c j) :
    Real.sqrt (∑ j, lpNorm (reweight c j (u j) ∘ T j) 2 (σ j) ^ 2) ≤
      (C * ε⁻¹ ^ N) * seedJoinedCenterNorm reweight c u := by
  have hD : 0 ≤ C * ε⁻¹ ^ N := by positivity
  have h (j : J) := lpNorm_seed_chart_pullback_le (hT j) (reweight c j (u j))
    hD (hmeasure j)
  calc
    _ ≤ ∑ j, lpNorm (reweight c j (u j) ∘ T j) 2 (σ j) :=
      Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => lpNorm_nonneg,
        Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => lpNorm_nonneg)⟩
    _ ≤ ∑ j, (C * ε⁻¹ ^ N) * ‖reweight c j (u j)‖ := Finset.sum_le_sum fun j _ => h j
    _ = _ := by rw [seedJoinedCenterNorm, Finset.mul_sum]


/-- The normalized ball reciprocal has a fixed-coefficient amplitude increment
controlled by the size of the trial spatial first jet and the normalized gap. -/
theorem abs_seed_ball_reciprocal_amplitude_increment_le
    {n : ℕ} {p v : SeedFirstJet n} (P₁ : ℝ) {α ε B κ : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hB : 0 ≤ B) (hκ : 0 < κ)
    (hW : κ * α ≤ seedSpacelike p) (hv : ∑ i, v.2 i ^ 2 ≤ B ^ 2)
    (hsmall : ε * B ≤ κ / 3) (hunit : α * ε * B ≤ 2) :
    |(P₁ + seedSpacelike p / seedSpacelike (seedJetSegment p v (α * ε / 2) 1)) -
      (P₁ + seedSpacelike p / seedSpacelike (seedJetSegment p v (α * ε / 2) 0))| ≤
      3 * ε * B / κ := by
  have hp : seedSpacelike p ≠ 0 := ((mul_pos hκ hα).trans_le hW).ne'
  rw [add_sub_add_left_eq_sub, show seedJetSegment p v (α * ε / 2) 0 = p by
    simp [seedJetSegment], div_self hp]
  exact abs_seed_normalized_spacelike_reciprocal_sub_one_le hα hε hB hκ hW hv hsmall hunit
    ⟨zero_le_one, le_rfl⟩

/-- The outer slope increment is linear in the varied first jet. -/
theorem norm_seed_outerSlope_amplitude_increment_le
    (P₁ α : ℝ) (p v : AcousticOuterFirstJet) :
    ‖(P₁ + acousticOuterSlope α (p + v)) - (P₁ + acousticOuterSlope α p)‖ ≤ |α| * ‖v‖ := by
  rw [add_sub_add_left_eq_sub]
  change ‖(1 + α * (p.2.1 + v.2.1)) - (1 + α * p.2.1)‖ ≤ _
  rw [show (1 + α * (p.2.1 + v.2.1)) - (1 + α * p.2.1) = α * v.2.1 by ring, norm_mul,
    Real.norm_eq_abs α]
  exact mul_le_mul_of_nonneg_left
    ((norm_fst_le v.2).trans (norm_snd_le v)) (abs_nonneg _)

/-- Integrating the outer metric numerator's amplitude derivative controls its
increment by the varied first jet. The additive coefficient is fixed on the segment. -/
theorem norm_seed_outerNumerator_amplitude_increment_le
    (P₁ α L κ : ℝ) (p v : AcousticOuterFirstJet) {B : ℝ}
    (hB : ∀ t ∈ Icc (0 : ℝ) 1, ‖p + t • v‖ ≤ B) :
    ‖(P₁ + acousticOuterNumerator α L κ (p + v)) -
      (P₁ + acousticOuterNumerator α L κ p)‖ ≤
      (2 + 2 * |α * κ| * B + 4 * |α * ScaledAcousticJet.angularCoeff α L κ| * B) * ‖v‖ := by
  let A := α * ScaledAcousticJet.angularCoeff α L κ
  let a (t : ℝ) := acousticOuterNumerator α L κ (p + t • v)
  let da (t : ℝ) := 2 * v.1 - α * κ * (2 * (p.1 + t * v.1) * v.1) -
    A * (2 * (p.2.2.1 + t * v.2.2.1) * v.2.2.1 + 2 * (p.2.2.2 + t * v.2.2.2) * v.2.2.2)
  have hder (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) : HasDerivAt a (da t) t :=
    hasDerivAt_seed_outer_numerator α L κ p v t
  have hcont : Continuous da := by dsimp only [da]; fun_prop
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, zero_le_one⟩)
  have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖da t‖ ≤ (2 + 2 * |α * κ| * B + 4 * |A| * B) * ‖v‖ := by
    let q := p + t • v
    have hq₀ : ‖q.1‖ ≤ B := (norm_fst_le q).trans (hB t ht)
    have hq₁ : ‖q.2.2.1‖ ≤ B :=
      (norm_fst_le q.2.2).trans ((norm_snd_le q.2).trans ((norm_snd_le q).trans (hB t ht)))
    have hq₂ : ‖q.2.2.2‖ ≤ B :=
      (norm_snd_le q.2.2).trans ((norm_snd_le q.2).trans ((norm_snd_le q).trans (hB t ht)))
    have hv₀ : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
    have hv₁ : ‖v.2.2.1‖ ≤ ‖v‖ :=
      (norm_fst_le v.2.2).trans ((norm_snd_le v.2).trans (norm_snd_le v))
    have hv₂ : ‖v.2.2.2‖ ≤ ‖v‖ :=
      (norm_snd_le v.2.2).trans ((norm_snd_le v.2).trans (norm_snd_le v))
    have hmul {x y : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ ‖v‖) :
        ‖2 * x * y‖ ≤ 2 * B * ‖v‖ := by
      simp only [norm_mul, Real.norm_ofNat]
      gcongr
    have hrad : ‖α * κ * (2 * q.1 * v.1)‖ ≤ |α * κ| * (2 * B * ‖v‖) := by
      rw [norm_mul, Real.norm_eq_abs (α * κ)]
      exact mul_le_mul_of_nonneg_left (hmul hq₀ hv₀) (abs_nonneg _)
    have hang : ‖A * (2 * q.2.2.1 * v.2.2.1 + 2 * q.2.2.2 * v.2.2.2)‖ ≤
        |A| * (2 * B * ‖v‖ + 2 * B * ‖v‖) := by
      rw [norm_mul, Real.norm_eq_abs A]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add (hmul hq₁ hv₁) (hmul hq₂ hv₂))) (abs_nonneg _)
    change ‖2 * v.1 - α * κ * (2 * q.1 * v.1) -
      A * (2 * q.2.2.1 * v.2.2.1 + 2 * q.2.2.2 * v.2.2.2)‖ ≤ _
    have hv' : ‖2 * v.1‖ ≤ 2 * ‖v‖ := by
      rw [norm_mul, Real.norm_ofNat]
      gcongr
    calc
      _ ≤ (‖2 * v.1‖ + ‖α * κ * (2 * q.1 * v.1)‖) +
          ‖A * (2 * q.2.2.1 * v.2.2.1 + 2 * q.2.2.2 * v.2.2.2)‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ (2 * ‖v‖ + |α * κ| * (2 * B * ‖v‖)) +
          |A| * (2 * B * ‖v‖ + 2 * B * ‖v‖) := add_le_add (add_le_add hv' hrad) hang
      _ = _ := by ring
  have hinc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (f := a) (fun t ht =>
      hder t (by simpa only [uIcc_of_le zero_le_one] using ht)) (hcont.intervalIntegrable 0 1)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (f := da) (C := (2 + 2 * |α * κ| * B + 4 * |A| * B) * ‖v‖)
      (fun t ht => by
        rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
        exact hb t ⟨ht.1.le, ht.2⟩)
  rw [hinc] at h
  rw [add_sub_add_left_eq_sub]
  simpa only [a, A, one_smul, zero_smul, add_zero, sub_zero, abs_one, mul_one] using h


/-- Representatives of the five circle coordinates, with only the angle
coordinates taken modulo one. -/
@[expose] def seedChartFromReal (x : Fin 3 ⊕ Fin 2 → ℝ) :
    (Fin 3 → ℝ) × UnitAddTorus (Fin 2) :=
  (fun i => x (.inl i), fun j => (x (.inr j) : UnitAddCircle))

/-- Lebesgue measure restricted to the five representative intervals. -/
@[expose] def seedUnitCellMeasure : Measure (Fin 3 ⊕ Fin 2 → ℝ) :=
  volume.restrict {x | ∀ i, x i ∈ Ioc (0 : ℝ) 1}

private theorem continuous_seedChartFromReal : Continuous seedChartFromReal := by
  apply Continuous.prodMk
  · exact continuous_pi fun i => continuous_apply (Sum.inl i : Fin 3 ⊕ Fin 2)
  · apply continuous_pi
    intro j
    exact (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply (Sum.inr j : Fin 3 ⊕ Fin 2))

/-- The localized square integral is the square of the (L^2) seminorm in
the representative cell. -/
theorem seedChartSquareIntegral_eq_lpNorm_sq
    {f : (Fin 3 → ℝ) × UnitAddTorus (Fin 2) → ℂ} (hf : Continuous f) :
    seedChartSquareIntegral f = lpNorm (f ∘ seedChartFromReal) 2 seedUnitCellMeasure ^ 2 := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    (hf.comp continuous_seedChartFromReal).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← one_div, ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  rfl

/-- Six native slots, consisting of a chart jet and its five pure third derivatives. The
(L^2) chart losses give the same polynomial power in the pointwise estimate. For a
second jet the slots use derivatives through order four of the first jet. -/
theorem norm_seed_localized_chart_le_joinedCenterNorm
    {K : Type*} {X : Option (Fin 3 ⊕ Fin 2) → Type*} [∀ j, MeasurableSpace (X j)]
    {μ : (j : Option (Fin 3 ⊕ Fin 2)) → Measure (X j)}
    {ν : K → (j : Option (Fin 3 ⊕ Fin 2)) → Measure (X j)}
    (reweight : (c : K) → (j : Option (Fin 3 ⊕ Fin 2)) →
      Lp ℂ 2 (μ j) →L[ℝ] Lp ℂ 2 (ν c j)) (c : K) (u : SeedJoinedSlots (fun _ => ℂ) μ)
    (T : (j : Option (Fin 3 ⊕ Fin 2)) → (Fin 3 ⊕ Fin 2 → ℝ) → X j)
    (hT : ∀ j, Measurable (T j)) {C ε : ℝ} (N : ℕ) (hC : 0 ≤ C) (hε : 0 < ε)
    (hmeasure : ∀ j, Measure.map (T j) seedUnitCellMeasure ≤
      ENNReal.ofReal ((C * ε⁻¹ ^ N) ^ 2) • ν c j)
    (f : (Fin 3 → ℝ) × UnitAddTorus (Fin 2) → ℂ)
    (g : (Fin 3 ⊕ Fin 2) → Fin 3 → (Fin 3 → ℝ) × UnitAddTorus (Fin 2) → ℂ)
    (hf : Continuous f) (hg : ∀ i j, Continuous (g i j))
    (hread : ∀ j, j.elim f (fun i => g i 2) ∘ seedChartFromReal =ᵐ[seedUnitCellMeasure]
      reweight c j (u j) ∘ T j)
    {η : ℝ} (hη : 0 < η)
    (hz : ∀ x θ j, x j < η ∨ 1 - η < x j →
      f (x, θ) = 0 ∧ ∀ i k, g i k (x, θ) = 0)
    (hd₀ : ∀ i z, HasDerivAt (fun t : ℝ => f (seedChartShift i t z)) (g i 0 z) 0)
    (hd : ∀ i (j : Fin 2) z,
      HasDerivAt (fun t : ℝ => g i j.castSucc (seedChartShift i t z)) (g i j.succ z) 0)
    (x : Fin 3 → ℝ) (θ : UnitAddTorus (Fin 2)) (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1) :
    ‖f (x, θ)‖ ≤
      (8 * Real.sqrt (∑' k : Fin 5 → ℤ, ((1 + ‖k‖) ^ (6 : ℕ))⁻¹)) *
        ((C * ε⁻¹ ^ N) * seedJoinedCenterNorm reweight c u) := by
  have h := norm_seed_localized_chart_le_three_derivatives f g hf hg hη hz hd₀ hd x θ hx
  have hb := seed_chart_firstJet_square_sum_le_joinedCenterNorm reweight c u
    (fun _ => seedUnitCellMeasure) T hT N hC hε hmeasure
  have hslot (j : Option (Fin 3 ⊕ Fin 2)) :
      seedChartSquareIntegral (j.elim f (fun i => g i 2)) =
        lpNorm (reweight c j (u j) ∘ T j) 2 seedUnitCellMeasure ^ 2 := by
    have hj : Continuous (j.elim f (fun i => g i 2)) := by
      cases j with
      | none => exact hf
      | some i => exact hg i 2
    rw [seedChartSquareIntegral_eq_lpNorm_sq hj]
    simp only [← toReal_eLpNorm, eLpNorm_congr_ae (hread j)]
  rw [Fintype.sum_option] at hb
  have hsum : (∑ i, seedChartSquareIntegral (g i 2)) =
      ∑ i, lpNorm (reweight c (.some i) (u (.some i)) ∘ T (.some i)) 2 seedUnitCellMeasure ^ 2 :=
    Finset.sum_congr rfl fun i _ => hslot (.some i)
  have hsq : Real.sqrt (seedChartSquareIntegral f + ∑ i, seedChartSquareIntegral (g i 2)) ≤
      (C * ε⁻¹ ^ N) * seedJoinedCenterNorm reweight c u := by
    have h₀ : seedChartSquareIntegral f =
        lpNorm (reweight c none (u none) ∘ T none) 2 seedUnitCellMeasure ^ 2 := hslot none
    rwa [h₀, hsum]
  refine h.trans ?_
  have h8 : Real.sqrt 64 = 8 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 64), h8]
  rw [← mul_assoc, mul_comm (Real.sqrt _) 8]
  exact mul_le_mul_of_nonneg_left hsq (by positivity)


/-- Euclidean volume on a centered Cartesian ball costs at most the maximum time
component there when compared with hyperbolic volume. -/
theorem seed_lintegral_euclidean_le_centered_hyperbolic {r : ℝ} {g : Space → ℝ≥0∞}
    (hg : Measurable g) :
    (∫⁻ y in Metric.closedBall (0 : Space) (Real.sinh r), g y) ≤
      ENNReal.ofReal (Real.cosh r) *
        (∫⁻ y in Metric.closedBall (0 : Space) (Real.sinh r), g y ∂hyperbolicChartVolume) := by
  let B := Metric.closedBall (0 : Space) (Real.sinh r)
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hden : Measurable fun x : Space => ENNReal.ofReal (joinedHyperboloidTime x)⁻¹ := by
    unfold joinedHyperboloidTime
    fun_prop
  rw [hyperbolicChartVolume, restrict_withDensity hB,
    lintegral_withDensity_eq_lintegral_mul _ hden hg, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' hB
  intro y hy
  have hyn : ‖y‖ ≤ Real.sinh r := by simpa only [B, Metric.mem_closedBall, dist_zero_right] using hy
  have htime : 0 < joinedHyperboloidTime y := by unfold joinedHyperboloidTime; positivity
  have htime' : joinedHyperboloidTime y ≤ Real.cosh r := by
    rw [joinedHyperboloidTime, ← Real.cosh_arsinh, Real.cosh_le_cosh,
      abs_of_nonneg (Real.arsinh_nonneg_iff.mpr (norm_nonneg y))]
    exact ((Real.arsinh_le_arsinh.mpr hyn).trans_eq (Real.arsinh_sinh r)).trans (le_abs_self _)
  change g y ≤ ENNReal.ofReal (Real.cosh r) * (ENNReal.ofReal (joinedHyperboloidTime y)⁻¹ * g y)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.cosh_pos r).le]
  have h1 : (1 : ℝ) ≤ Real.cosh r * (joinedHyperboloidTime y)⁻¹ :=
    (le_div_iff₀ htime).2 (by simpa only [one_mul] using htime')
  have h2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.cosh r * (joinedHyperboloidTime y)⁻¹) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal h1
  exact le_mul_of_one_le_left' h2

/-- In centered boosted Cartesian coordinates, both angles survive the transfer
from the localized native ball integral to Euclidean volume. The two losses
come from the volume density and the oscillation of the log weight. -/
theorem seed_lintegral_boosted_euclidean_le_center_weighted
    {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ)
    (ε : ℝ) (N : ℕ) {ψ : ℝ → ℝ} (hψ : ∀ s, 0 ≤ ψ s) (c : Space)
    {r B A : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hB : 0 ≤ B)
    (hscale : B * ((2 * r) * Real.cosh 2) ≤ A)
    (hd : ∀ y ∈ Metric.closedBall (0 : Space) (Real.sinh (2 * r)),
      DifferentiableAt ℝ (fun u => Real.log
        (hyperbolicBallRho ε N ψ (‖c‖⁻¹ • c) (joinedHyperboloidBoost u (-c)))) y)
    (hgrad : ∀ y ∈ Metric.closedBall (0 : Space) (Real.sinh (2 * r)),
      ‖fderiv ℝ (fun u => Real.log
        (hyperbolicBallRho ε N ψ (‖c‖⁻¹ • c) (joinedHyperboloidBoost u (-c)))) y‖ ≤ B)
    (g : Space × Θ → ℝ≥0∞) (hg : ∀ θ, Measurable fun x => g (x, θ)) :
    (∫⁻ θ, ∫⁻ y in Metric.closedBall (0 : Space) (Real.sinh (2 * r)),
      g (joinedHyperboloidBoost y (-c), θ) ∂volume ∂ν) ≤
      ENNReal.ofReal (Real.cosh (2 * r) * Real.exp A) *
        (∫⁻ θ, ∫⁻ x in hyperbolicChartClosedBall c (2 * r),
          ENNReal.ofReal (hyperbolicBallRho ε N ψ (‖c‖⁻¹ • c) x) * g (x, θ)
          ∂hyperbolicChartVolume ∂ν) := by
  have hboost : Measurable fun x => joinedHyperboloidBoost x (-c) :=
    (contDiff_joinedHyperboloidBoost_fixed (-c)).continuous.measurable
  have h :
      (∫⁻ θ, ∫⁻ y in Metric.closedBall (0 : Space) (Real.sinh (2 * r)),
        g (joinedHyperboloidBoost y (-c), θ) ∂volume ∂ν) ≤
        ENNReal.ofReal (Real.cosh (2 * r)) *
          (∫⁻ θ, ∫⁻ x in hyperbolicChartClosedBall c (2 * r), g (x, θ)
            ∂hyperbolicChartVolume ∂ν) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro θ
    dsimp only
    rw [seed_lintegral_boosted_ball c (2 * r) (hg θ)]
    exact seed_lintegral_euclidean_le_centered_hyperbolic ((hg θ).comp hboost)
  rw [ENNReal.ofReal_mul (Real.cosh_pos _).le, mul_assoc]
  exact h.trans (mul_le_mul_right
    (seed_lintegral_ball_le_center_weighted ν ε N hψ c hr hr1 hB hscale hd hgrad g) _)


/-- The outer shell weight on a cap of physical aperture (J	heta) has
frequency times aperture bounded by (4arepsilon^{N+1}J	heta). -/
theorem seed_outer_cap_frequency_mul_aperture_le {ε ℓ α θ : ℝ} (N : ℕ)
    (hε : 0 < ε) (hθ : 0 ≤ θ)
    (hc : 0 ≤ radialXi α (ε ^ 2 * ℓ) (radialCut ε))
    (hξ : radialXi α (ε ^ 2 * ℓ) (radialCut ε) ≤ radialXi α (ε ^ 2 * ℓ) 1)
    (hξ₁ : 1 ≤ radialXi α (ε ^ 2 * ℓ) 1) :
    (ε ^ N * Real.exp ((1 - ε ^ 3) * radialXi α (ε ^ 2 * ℓ) (radialCut ε))) * θ ≤
      (4 * ε ^ (N + 1)) * (radialOuterRadius ε ℓ α * θ) := by
  let ξ₁ := radialXi α (ε ^ 2 * ℓ) 1
  let ξc := radialXi α (ε ^ 2 * ℓ) (radialCut ε)
  have hexp : Real.exp ((1 - ε ^ 3) * ξc) ≤ Real.exp ξ₁ :=
    Real.exp_le_exp.mpr
      ((mul_le_of_le_one_left hc (sub_le_self _ (pow_nonneg hε.le _))).trans hξ)
  have hpos : 2 ≤ Real.exp ξ₁ := by linarith only [Real.add_one_le_exp ξ₁, hξ₁]
  have hneg : Real.exp (-ξ₁) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hξ₁])
  have hs : Real.exp ξ₁ ≤ 4 * Real.sinh ξ₁ := by
    rw [Real.sinh_eq]
    linarith only [hpos, hneg]
  calc
    _ ≤ (ε ^ N * (4 * Real.sinh ξ₁)) * θ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hexp.trans hs) (by positivity)) hθ
    _ = _ := by
      rw [radialOuterRadius, pow_succ]
      change _ = (4 * (ε ^ N * ε)) * ((Real.sinh ξ₁ / ε) * θ)
      field_simp [hε.ne']

/-- The numerator's fixed-coefficient amplitude increment obeys the same
(L^2) estimate at every localization measure. Its polynomial cost is the
explicit pointwise bound on the segment coefficients. -/
theorem lpNorm_seed_outerNumerator_amplitude_increment_le
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (P₁ κ : X → ℝ) (α L : ℝ) (p v : X → AcousticOuterFirstJet)
    {B C ε : ℝ} (N : ℕ) (hC : 0 ≤ C) (hε : 0 < ε) (hv : MemLp v 2 μ)
    (hB : ∀ x t, t ∈ Icc (0 : ℝ) 1 → ‖p x + t • v x‖ ≤ B)
    (hcoeff : ∀ x, 2 + 2 * |α * κ x| * B +
      4 * |α * ScaledAcousticJet.angularCoeff α L (κ x)| * B ≤ C * ε⁻¹ ^ N) :
    lpNorm (fun x => (P₁ x + acousticOuterNumerator α L (κ x) (p x + v x)) -
      (P₁ x + acousticOuterNumerator α L (κ x) (p x))) 2 μ ≤
      (C * ε⁻¹ ^ N) * lpNorm v 2 μ := by
  let D := C * ε⁻¹ ^ N
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hmul (x : X) :
      ‖(P₁ x + acousticOuterNumerator α L (κ x) (p x + v x)) -
        (P₁ x + acousticOuterNumerator α L (κ x) (p x))‖ ≤ D * ‖v x‖ :=
    (norm_seed_outerNumerator_amplitude_increment_le (P₁ x) α L (κ x) (p x) (v x)
      (hB x)).trans (mul_le_mul_of_nonneg_right (hcoeff x) (norm_nonneg _))
  refine (lpNorm_mono_real (hv.norm.const_mul D) hmul).trans_eq ?_
  change lpNorm (D • fun x => ‖v x‖) 2 μ = D * lpNorm v 2 μ
  rw [lpNorm_const_smul]
  change ‖D‖ * lpNorm (fun x => ‖v x‖) 2 μ = _
  rw [Real.norm_of_nonneg hD, lpNorm_norm hv.aestronglyMeasurable]


private theorem seed_map_le_smul_of_lintegral
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {T : X → Y} (hT : Measurable T) {μ : Measure X} {ν : Measure Y} {a : ℝ≥0∞}
    (h : ∀ g : Y → ℝ≥0∞, Measurable g → (∫⁻ x, g (T x) ∂μ) ≤ a * ∫⁻ y, g y ∂ν) :
    Measure.map T μ ≤ a • ν := by
  apply Measure.le_iff.mpr
  intro s hs
  let g : Y → ℝ≥0∞ := s.indicator 1
  have hg : Measurable g := (measurable_const : Measurable fun _ : Y => (1 : ℝ≥0∞)).indicator hs
  have hm : (∫⁻ y, g y ∂Measure.map T μ) = ∫⁻ x, g (T x) ∂μ := lintegral_map hg hT
  have h' := h g hg
  rw [← hm] at h'
  simpa only [g, lintegral_indicator_one hs, smul_apply, smul_eq_mul] using h'

/-- The cap comparison as a measure domination, suitable for pulling back
joined (L^2) slots by the scaled projection chart. -/
theorem seed_map_scaled_cap_le_weighted
    {ε ℓ α θ : ℝ} (N : ℕ) (hε : 0 ≤ ε) (hJ : 0 < radialOuterRadius ε ℓ α)
    (hθ : 0 ≤ θ) (hθπ : θ < Real.pi / 2) (p : UnitSphere) :
    let J := radialOuterRadius ε ℓ α
    let H := ε ^ N * Real.exp ((1 - ε ^ 3) * radialXi α (ε ^ 2 * ℓ) (radialCut ε))
    Measure.map (frameChartDirection p J) (volume.restrict (frameChartDisk (J * Real.sin θ))) ≤
      ENNReal.ofReal (1 + (H * θ) ^ 2) •
        (((physicalSphereArea J).restrict (physicalRoundDisk p J (J * Real.sin θ))).withDensity
          (fun w => ENNReal.ofReal (radialOuterRho ε ℓ α N p w))) := by
  dsimp only
  apply seed_map_le_smul_of_lintegral (measurable_frameChartDirection _ _)
  intro g hg
  have hd : Measurable fun w : UnitSphere => ENNReal.ofReal (radialOuterRho ε ℓ α N p w) :=
    ((contDiff_radialOuterRho ε ℓ α N p).continuous.measurable.comp measurable_subtypeVal).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ hd hg]
  have h := seed_lintegral_shell_le_center_weighted (Measure.dirac (PUnit.unit : PUnit.{1}))
    N hε hJ hθ hθπ p (g := fun _ => g) (fun _ => hg)
  simpa only [lintegral_dirac, Pi.mul_apply] using h

/-- Centered Euclidean boost coordinates push forward to the localized weighted
hyperbolic measure with the stated chart loss. -/
theorem seed_map_boosted_ball_le_weighted
    (ε : ℝ) (N : ℕ) {ψ : ℝ → ℝ} (hψ : ∀ s, 0 ≤ ψ s) (hmψ : Measurable ψ) (c : Space)
    {r B A : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hB : 0 ≤ B)
    (hscale : B * ((2 * r) * Real.cosh 2) ≤ A)
    (hd : ∀ y ∈ Metric.closedBall (0 : Space) (Real.sinh (2 * r)),
      DifferentiableAt ℝ (fun u => Real.log
        (hyperbolicBallRho ε N ψ (‖c‖⁻¹ • c) (joinedHyperboloidBoost u (-c)))) y)
    (hgrad : ∀ y ∈ Metric.closedBall (0 : Space) (Real.sinh (2 * r)),
      ‖fderiv ℝ (fun u => Real.log
        (hyperbolicBallRho ε N ψ (‖c‖⁻¹ • c) (joinedHyperboloidBoost u (-c)))) y‖ ≤ B) :
    Measure.map (fun y => joinedHyperboloidBoost y (-c))
      (volume.restrict (Metric.closedBall (0 : Space) (Real.sinh (2 * r)))) ≤
      ENNReal.ofReal (Real.cosh (2 * r) * Real.exp A) •
        ((hyperbolicChartVolume.restrict (hyperbolicChartClosedBall c (2 * r))).withDensity
          (fun y => ENNReal.ofReal (hyperbolicBallRho ε N ψ (‖c‖⁻¹ • c) y))) := by
  apply seed_map_le_smul_of_lintegral (contDiff_joinedHyperboloidBoost_fixed (-c)).continuous.measurable
  intro g hg
  have hw : Measurable fun y => ENNReal.ofReal (hyperbolicBallRho ε N ψ (‖c‖⁻¹ • c) y) := by
    have ha : Measurable fun y : Space => Real.arsinh ‖y‖ :=
      (Real.continuous_arsinh.comp continuous_norm).measurable
    unfold hyperbolicBallRho
    fun_prop
  rw [lintegral_withDensity_eq_lintegral_mul _ hw hg]
  have h := seed_lintegral_boosted_euclidean_le_center_weighted (Measure.dirac (PUnit.unit : PUnit.{1}))
    ε N hψ c hr hr1 hB hscale hd hgrad (fun z => g z.1) (fun _ => hg)
  simpa only [lintegral_dirac, Pi.mul_apply] using h


/-- A spatial chart measure comparison has the same constant after taking the
product with an unchanged measured coordinate, including the two torus angles. -/
theorem seed_map_prod_chart_le_smul
    {X Y Θ : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Θ]
    {μ : Measure X} {ν : Measure Y} (ρ : Measure Θ) [SFinite ρ]
    {T : X → Y} (hT : Measurable T) {a : ℝ≥0∞} (h : Measure.map T μ ≤ a • ν) :
    Measure.map (Prod.map T (id : Θ → Θ)) (μ.prod ρ) ≤ a • ν.prod ρ := by
  rw [← Measure.map_prod_map μ ρ hT measurable_id, Measure.map_id, ← Measure.prod_smul_left]
  exact Measure.prod_mono h le_rfl

end

end NLW

module

public import NLW.Scalar.AbsoluteConvolution
public import NLW.Scalar.ShiftWeight
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Taylor cancellation for the convolution of a slowly varying symbol

A normalized kernel with vanishing moments removes the Taylor polynomial from the
convolution error. Peetre's inequality transports the derivative bound along each
Taylor segment, and the derivative cutoff supplies powers of the small parameter.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped ContDiff BigOperators Nat

private theorem iteratedDeriv_affine_line {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p : E → ℂ} {j m : ℕ} (hp : ContDiff ℝ j p) (hm : m ≤ j)
    (x v : E) (t : ℝ) :
    iteratedDeriv m (fun s : ℝ => p (x + s • v)) t =
      iteratedFDeriv ℝ m p (x + t • v) (fun _ => v) := by
  let A : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hA (s : ℝ) : A s = s • v := rfl
  have hs : ContDiff ℝ j (fun y : E => p (x + y)) :=
    hp.comp (contDiff_const.add contDiff_id)
  change iteratedDeriv m ((fun y : E => p (x + y)) ∘ A) t = _
  rw [iteratedDeriv_eq_iteratedFDeriv, A.iteratedFDeriv_comp_right hs t (by exact_mod_cast hm : (m : ℕ∞ω) ≤ j),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left]
  simp only [hA, one_smul]

private theorem norm_taylor_affine_remainder {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p : E → ℂ} {k : ℕ} (hp : ContDiff ℝ (k + 1 : ℕ) p)
    (x v : E) {D : ℝ}
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (k + 1) p (x + t • v)‖ ≤ D) :
    ‖p (x + v) - (p x + ∑ m ∈ Finset.range k, ((↑(m + 1)! : ℝ)⁻¹) •
      iteratedFDeriv ℝ (m + 1) p x (fun _ => v))‖ ≤
      D * ‖v‖ ^ (k + 1) / (k ! : ℝ) := by
  let f : ℝ → ℂ := fun t => p (x + t • v)
  have hf : ContDiff ℝ (k + 1 : ℕ) f := hp.comp (by fun_prop)
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hder {m : ℕ} (hm : m ≤ k + 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      iteratedDerivWithin m f (Icc 0 1) t =
        iteratedFDeriv ℝ m p (x + t • v) (fun _ => v) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (hf.of_le (by exact_mod_cast hm)).contDiffAt ht]
    exact iteratedDeriv_affine_line hp hm x v t
  have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖iteratedDerivWithin (k + 1) f (Icc 0 1) t‖ ≤ D * ‖v‖ ^ (k + 1) := by
    rw [hder le_rfl ht]
    have hop := (iteratedFDeriv ℝ (k + 1) p (x + t • v)).le_opNorm (fun _ => v)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hop
    exact hop.trans (mul_le_mul_of_nonneg_right (hD t ht) (by positivity))
  have h := taylor_mean_remainder_bound (n := k) hf.contDiffOn
    (right_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hb
  have htaylor : taylorWithinEval f k (Icc 0 1) 0 1 =
      p x + ∑ m ∈ Finset.range k, ((↑(m + 1)! : ℝ)⁻¹) •
        iteratedFDeriv ℝ (m + 1) p x (fun _ => v) := by
    rw [taylor_within_apply, Finset.sum_range_succ', add_comm]
    simp only [sub_zero, one_pow, mul_one, Nat.factorial_zero, Nat.cast_one, inv_one,
      iteratedDerivWithin_zero, one_smul]
    congr 1
    · simp [f]
    · apply Finset.sum_congr rfl
      intro m hm
      rw [hder (by have := Finset.mem_range.mp hm; omega) (left_mem_Icc.mpr zero_le_one),
        zero_smul, add_zero]
  simpa only [htaylor, sub_zero, one_pow, mul_one, f, one_smul] using h

private theorem bracket_along_sub_segment (x η : Space) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    japaneseBracket x ≤ (2 * japaneseBracket η) * japaneseBracket (x + t • -η) := by
  have hs : japaneseBracket (t • η) ≤ japaneseBracket η := by
    have hnorm : ‖t • η‖ ≤ ‖η‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    exact Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) 1)
  have he : (x + t • -η) + t • η = x := by rw [smul_neg, neg_add_cancel_right]
  calc
    japaneseBracket x ≤ (2 * japaneseBracket (t • η)) * japaneseBracket (x + t • -η) := by
      simpa only [he] using japaneseBracket_add_le_mul (x + t • -η) (t • η)
    _ ≤ _ := by
      gcongr
      exact (japaneseBracket_pos _).le

private theorem derivative_bound_on_sub_segment {p : Space → ℂ} {j n R : ℕ}
    {C H : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1) (hC : 0 ≤ C) (hj : n + R ≤ j)
    (hdecay : ∀ y, ‖iteratedFDeriv ℝ j p y‖ ≤ C * (japaneseBracket y ^ j)⁻¹)
    (hzero : ∀ y, japaneseBracket y < (H ^ 4)⁻¹ → iteratedFDeriv ℝ j p y = 0)
    (x η : Space) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖iteratedFDeriv ℝ j p (x + t • -η)‖ ≤
      C * H ^ R * ((2 * japaneseBracket η) ^ n * (japaneseBracket x ^ n)⁻¹) := by
  let y := x + t • -η
  change ‖iteratedFDeriv ℝ j p y‖ ≤ _
  by_cases hy : japaneseBracket y < (H ^ 4)⁻¹
  · rw [hzero y hy, norm_zero]
    have := japaneseBracket_pos η
    have := japaneseBracket_pos x
    positivity
  have hyinv : (japaneseBracket y)⁻¹ ≤ H ^ 4 :=
    (inv_le_comm₀ (japaneseBracket_pos y) (pow_pos hH 4)).2 (le_of_not_gt hy)
  have hsmall : (japaneseBracket y ^ (j - n))⁻¹ ≤ H ^ R := by
    rw [← inv_pow]
    calc
      (japaneseBracket y)⁻¹ ^ (j - n) ≤ (H ^ 4) ^ (j - n) :=
        pow_le_pow_left₀ (inv_nonneg.mpr (japaneseBracket_pos y).le) hyinv _
      _ = H ^ (4 * (j - n)) := (pow_mul H 4 (j - n)).symm
      _ ≤ H ^ R := pow_le_pow_of_le_one hH.le hH₁ (by omega)
  have hshift : (japaneseBracket y ^ n)⁻¹ ≤
      (2 * japaneseBracket η) ^ n * (japaneseBracket x ^ n)⁻¹ := by
    apply (le_mul_inv_iff₀ (pow_pos (japaneseBracket_pos x) n)).2
    apply (inv_mul_le_iff₀' (pow_pos (japaneseBracket_pos y) n)).2
    rw [← mul_pow]
    exact pow_le_pow_left₀ (japaneseBracket_pos x).le (bracket_along_sub_segment x η ht) n
  have hsplit : (japaneseBracket y ^ j)⁻¹ =
      (japaneseBracket y ^ (j - n))⁻¹ * (japaneseBracket y ^ n)⁻¹ := by
    conv_lhs => rw [← Nat.sub_add_cancel (show n ≤ j by omega), pow_add, mul_inv]
  calc
    ‖iteratedFDeriv ℝ j p y‖ ≤ C * (japaneseBracket y ^ j)⁻¹ := hdecay y
    _ ≤ _ := by
      rw [hsplit, ← mul_assoc]
      have := japaneseBracket_pos y
      gcongr

/-- Ordinary norm moments imply Japanese bracket moments of every fixed order. -/
theorem integrable_norm_mul_japaneseBracket_pow {K : Space → ℂ} (hK : Integrable K)
    {m : ℕ} (hm : Integrable (fun η => ‖K η‖ * ‖η‖ ^ m)) :
    Integrable (fun η => ‖K η‖ * japaneseBracket η ^ m) := by
  have hmajor := (hK.norm.add hm).const_mul ((2 : ℝ) ^ m)
  refine hmajor.mono' (hK.norm.aestronglyMeasurable.mul
    (lipschitzWith_japaneseBracket.continuous.pow m).aestronglyMeasurable) ?_
  exact ae_of_all _ fun η => by
    have hb : japaneseBracket η ≤ 1 + ‖η‖ := by
      simpa [japaneseBracket] using japaneseBracket_add_le (0 : Space) η
    have hp : japaneseBracket η ^ m ≤ (2 : ℝ) ^ m * (1 + ‖η‖ ^ m) := by
      rcases le_or_gt ‖η‖ 1 with h | h
      · calc
          japaneseBracket η ^ m ≤ (2 : ℝ) ^ m :=
            pow_le_pow_left₀ (japaneseBracket_pos η).le (by linarith only [hb, h]) m
          _ ≤ _ := le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (pow_nonneg (norm_nonneg η) m))
      · calc
          japaneseBracket η ^ m ≤ (2 * ‖η‖) ^ m :=
            pow_le_pow_left₀ (japaneseBracket_pos η).le (by linarith only [hb, h]) m
          _ ≤ _ := by rw [mul_pow]; gcongr; exact le_add_of_nonneg_left zero_le_one
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (japaneseBracket_pos η).le _))]
    calc
      ‖K η‖ * japaneseBracket η ^ m ≤ ‖K η‖ * ((2 : ℝ) ^ m * (1 + ‖η‖ ^ m)) :=
        mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      _ = _ := by simp only [Pi.add_apply]; ring

private theorem integrable_mul_multilinear_diagonal {K : Space → ℂ} {m : ℕ}
    (h : Integrable (fun η => ‖K η‖ * ‖η‖ ^ m))
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin m => Space) ℂ)
    (hK : Integrable K) :
    Integrable (fun η => K η * L (fun _ => η)) := by
  have hL : Continuous (fun η : Space => L (fun _ => η)) :=
    L.coe_continuous.comp (continuous_pi fun _ => continuous_id)
  refine (h.const_mul ‖L‖).mono' (hK.aestronglyMeasurable.mul hL.aestronglyMeasurable) ?_
  exact ae_of_all _ fun η => by
    rw [norm_mul]
    have hLη := L.le_opNorm (fun _ => η)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hLη
    calc
      ‖K η‖ * ‖L (fun _ => η)‖ ≤ ‖K η‖ * (‖L‖ * ‖η‖ ^ m) :=
        mul_le_mul_of_nonneg_left hLη (norm_nonneg _)
      _ = _ := by ring

/-- A Taylor remainder of order `k + 1` bounds the convolution error of a unit-mass kernel.
Only moments up to degree `k`, and the absolute moment of order `n + k + 1`, are used.
The derivative cutoff gives the factor `H ^ R` when `n + R ≤ k + 1`. -/
theorem norm_complexConvolution_sub_le_of_taylor_moments {K p : Space → ℂ} {k n R : ℕ}
    {H C : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1) (hC : 0 ≤ C) (hj : n + R ≤ k + 1)
    (hK : Integrable K) (hK₀ : ∫ η, K η = 1)
    (hKm : ∀ m ≤ k, Integrable (fun η => ‖K η‖ * ‖η‖ ^ m))
    (hKtail : Integrable (fun η => ‖K η‖ * japaneseBracket η ^ (n + (k + 1))))
    (hcancel : ∀ m, 0 < m → m ≤ k →
      ∀ L : ContinuousMultilinearMap ℝ (fun _ : Fin m => Space) ℂ,
        ∫ η, K η • L (fun _ => η) = 0)
    (hp : ContDiff ℝ (k + 1 : ℕ) p)
    (hdecay : ∀ y, ‖iteratedFDeriv ℝ (k + 1) p y‖ ≤ C * (japaneseBracket y ^ (k + 1))⁻¹)
    (hzero : ∀ y, japaneseBracket y < (H ^ 4)⁻¹ → iteratedFDeriv ℝ (k + 1) p y = 0)
    (x : Space) :
    ‖complexConvolution K p x - p x‖ ≤
      (C * 2 ^ n / (k ! : ℝ) * (∫ η, ‖K η‖ * japaneseBracket η ^ (n + (k + 1)))) *
        H ^ R * (japaneseBracket x ^ n)⁻¹ := by
  let L (m : ℕ) : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => Space) ℂ :=
    ((↑(m + 1)! : ℝ)⁻¹) • (iteratedFDeriv ℝ (m + 1) p x).compContinuousLinearMap
      (fun _ => -ContinuousLinearMap.id ℝ Space)
  let T (η : Space) := p x + ∑ m ∈ Finset.range k, L m (fun _ => η)
  let D := C * 2 ^ n / (k ! : ℝ) * H ^ R * (japaneseBracket x ^ n)⁻¹
  have hT (η : Space) : T η = p x + ∑ m ∈ Finset.range k, ((↑(m + 1)! : ℝ)⁻¹) •
      iteratedFDeriv ℝ (m + 1) p x (fun _ => -η) := by
    simp only [T, L, smul_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, neg_apply,
      ContinuousLinearMap.id_apply]
  have herr (η : Space) : ‖p (x - η) - T η‖ ≤ D * japaneseBracket η ^ (n + (k + 1)) := by
    rw [hT, sub_eq_add_neg]
    refine (norm_taylor_affine_remainder hp x (-η) (fun _ ht =>
      derivative_bound_on_sub_segment hH hH₁ hC hj hdecay hzero x η ht)).trans ?_
    rw [norm_neg]
    have := japaneseBracket_pos η
    have := japaneseBracket_pos x
    have hpow := pow_le_pow_left₀ (norm_nonneg η) (norm_le_japaneseBracket η) (k + 1)
    calc
      _ ≤ (C * H ^ R * ((2 * japaneseBracket η) ^ n * (japaneseBracket x ^ n)⁻¹)) *
            japaneseBracket η ^ (k + 1) / (k ! : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
          (Nat.cast_nonneg _)
      _ = _ := by unfold D; rw [mul_pow, pow_add]; ring
  have hdiag (m : ℕ) (hm : m ∈ Finset.range k) :
      Integrable (fun η => K η * L m (fun _ => η)) :=
    integrable_mul_multilinear_diagonal (hKm (m + 1) (Finset.mem_range.mp hm)) (L m) hK
  have heval (η : Space) : K η * T η =
      K η * p x + ∑ m ∈ Finset.range k, K η * L m (fun _ => η) := by
    simp only [T, mul_add, Finset.mul_sum]
  have hTi : Integrable (fun η => K η * T η) := by
    simp_rw [heval]
    exact (hK.mul_const _).add (integrable_finsetSum _ hdiag)
  have hTint : ∫ η, K η * T η = p x := by
    simp_rw [heval]
    rw [integral_add (hK.mul_const _) (integrable_finsetSum _ hdiag), integral_finsetSum _ hdiag,
      integral_mul_const, hK₀, one_mul]
    refine add_eq_left.mpr (Finset.sum_eq_zero fun m hm => ?_)
    exact hcancel (m + 1) (Nat.succ_pos _) (Finset.mem_range.mp hm) (L m)
  have hTc : Continuous T := continuous_const.add
    (continuous_finsetSum _ fun m _ => (L m).coe_continuous.comp (continuous_pi fun _ => continuous_id))
  have hmajor := hKtail.const_mul D
  have hbound : ∀ᵐ η, ‖K η * (p (x - η) - T η)‖ ≤
      D * (‖K η‖ * japaneseBracket η ^ (n + (k + 1))) :=
    ae_of_all _ fun η => by
      rw [norm_mul, mul_left_comm D]
      exact mul_le_mul_of_nonneg_left (herr η) (norm_nonneg _)
  have hpmeas : Continuous (fun η => p (x - η)) :=
    hp.continuous.comp (continuous_const.sub continuous_id)
  have hrem := hmajor.mono'
    (hK.aestronglyMeasurable.mul (hpmeas.sub hTc).aestronglyMeasurable) hbound
  have hconv : Integrable (fun η => K η * p (x - η)) := by
    convert hrem.add hTi using 1
    funext η
    change K η * p (x - η) = K η * (p (x - η) - T η) + K η * T η
    rw [mul_sub, sub_add_cancel]
  calc
    ‖complexConvolution K p x - p x‖ = ‖∫ η, K η * (p (x - η) - T η)‖ := by
      simp only [complexConvolution, mul_sub, integral_sub hconv hTi, hTint]
    _ ≤ ∫ η, D * (‖K η‖ * japaneseBracket η ^ (n + (k + 1))) :=
      norm_integral_le_of_norm_le hmajor hbound
    _ = _ := by rw [integral_const_mul]; unfold D; ring

/-- A smooth symbol with the derivative cutoff has arbitrarily rapid joint decay of its
convolution error in the small parameter and the output frequency. The displayed constant
depends on the kernel and the derivative bound of order `n + R + 1`. -/
theorem norm_complexConvolution_sub_le_of_vanishing_moments {K p : Space → ℂ} {H : ℝ}
    {C : ℕ → ℝ} (hH : 0 < H) (hH₁ : H ≤ 1) (hC : ∀ j, 0 ≤ C j)
    (hK : Integrable K) (hK₀ : ∫ η, K η = 1)
    (hKm : ∀ m : ℕ, Integrable (fun η => ‖K η‖ * ‖η‖ ^ m))
    (hcancel : ∀ m, 0 < m → ∀ L : ContinuousMultilinearMap ℝ (fun _ : Fin m => Space) ℂ,
      ∫ η, K η • L (fun _ => η) = 0)
    (hp : ContDiff ℝ ∞ p)
    (hdecay : ∀ j : ℕ, 0 < j → ∀ y,
      ‖iteratedFDeriv ℝ j p y‖ ≤ C j * (japaneseBracket y ^ j)⁻¹)
    (hzero : ∀ j : ℕ, 0 < j → ∀ y,
      japaneseBracket y < (H ^ 4)⁻¹ → iteratedFDeriv ℝ j p y = 0)
    (n R : ℕ) (x : Space) :
    ‖complexConvolution K p x - p x‖ ≤
      (C (n + R + 1) * 2 ^ n / (↑(n + R)! : ℝ) *
        (∫ η, ‖K η‖ * japaneseBracket η ^ (n + (n + R + 1)))) *
        H ^ R * (japaneseBracket x ^ n)⁻¹ :=
  norm_complexConvolution_sub_le_of_taylor_moments hH hH₁ (hC _) (Nat.le_succ _) hK hK₀
    (fun m _ => hKm m) (integrable_norm_mul_japaneseBracket_pow hK (hKm _))
    (fun m hm _ => hcancel m hm) (hp.of_le (by simp))
    (hdecay _ (Nat.succ_pos _)) (hzero _ (Nat.succ_pos _)) x

end NLW

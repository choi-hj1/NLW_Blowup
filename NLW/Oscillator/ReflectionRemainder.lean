module

public import NLW.Oscillator.HillStability
public import NLW.Oscillator.ReflectionNumerator

import NLW.Oscillator.EvenRemainder
import NLW.Oscillator.LimitingReflection
import NLW.Oscillator.TransferJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Low-frequency reflection remainders from regular transfer comparisons -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "N₀" => (fun (T u : ℝ) => hillTransfer u continuous_limiting_pulse (-T) T)

private theorem abs_iteratedDeriv_four_reflectionNumerator_sub_le
    {M N : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {K : ℝ}
    (hM : ∀ i j, ContDiff ℝ 4 (fun u => M u i j))
    (hN : ∀ i j, ContDiff ℝ 4 (fun u => N u i j))
    (hjet : ∀ k : ℕ, k ≤ 4 → ∀ i j u, |u| ≤ 1 →
      |iteratedDeriv k (fun v => M v i j - N v i j) u| ≤ K)
    {u : ℝ} (hu : |u| ≤ 1) :
    |iteratedDeriv 4 (fun v => reflectionNumerator v (M v) -
      reflectionNumerator v (N v)) u| ≤ 22 * K := by
  let a := fun v => M v 1 0 - N v 1 0
  let b := fun v => M v 0 1 - N v 0 1
  have ha : ContDiff ℝ 4 a := (hM 1 0).sub (hN 1 0)
  have hb : ContDiff ℝ 4 b := (hM 0 1).sub (hN 0 1)
  have hs : ContDiff ℝ 4 (fun v : ℝ => v ^ 2) := contDiff_id.pow 2
  have hsub : (fun v => reflectionNumerator v (M v) - reflectionNumerator v (N v)) =
      (fun v => a v + v ^ 2 * b v) := by
    funext v
    simp only [reflectionNumerator, a, b]
    ring
  have hprod : iteratedDeriv 4 (fun v => v ^ 2 * b v) u =
      u ^ 2 * iteratedDeriv 4 b u + 8 * u * iteratedDeriv 3 b u +
        12 * iteratedDeriv 2 b u := by
    rw [iteratedDeriv_fun_mul hs.contDiffAt hb.contDiffAt]
    norm_num [Finset.sum_range_succ, iteratedDeriv_pow, Nat.descFactorial_succ, Nat.choose]
    ring_nf
    exact Or.inl trivial
  rw [hsub, iteratedDeriv_fun_add ha.contDiffAt (hs.mul hb).contDiffAt, hprod]
  have ha₄ : |iteratedDeriv 4 a u| ≤ K := hjet 4 le_rfl 1 0 u hu
  have hb₄ : |iteratedDeriv 4 b u| ≤ K := hjet 4 le_rfl 0 1 u hu
  have hb₃ : |iteratedDeriv 3 b u| ≤ K := hjet 3 (by decide) 0 1 u hu
  have hb₂ : |iteratedDeriv 2 b u| ≤ K := hjet 2 (by decide) 0 1 u hu
  have h₄ : |u ^ 2 * iteratedDeriv 4 b u| ≤ K := by
    rw [abs_mul, abs_sq]
    simpa only [one_mul] using
      mul_le_mul ((sq_le_one_iff_abs_le_one u).mpr hu) hb₄ (abs_nonneg _) zero_le_one
  have h₃ : |8 * u * iteratedDeriv 3 b u| ≤ 8 * K := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [one_mul] using mul_le_mul hu hb₃ (abs_nonneg _) zero_le_one
  have h₂ : |12 * iteratedDeriv 2 b u| ≤ 12 * K := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12)]
    exact mul_le_mul_of_nonneg_left hb₂ (by norm_num)
  calc
    _ ≤ |iteratedDeriv 4 a u| +
        (|u ^ 2 * iteratedDeriv 4 b u| + |8 * u * iteratedDeriv 3 b u| +
          |12 * iteratedDeriv 2 b u|) :=
      (abs_add_le _ _).trans (add_le_add le_rfl
        ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)))
    _ ≤ 22 * K := by linarith only [ha₄, h₄, h₃, h₂]

/-- For an even, entrywise `C⁴` regular transfer, comparison through four frequency
derivatives with the limiting pulse on growing centered intervals gives a quartic
bound on the reflection numerator over the closed unit frequency interval.
Only the values of the limiting pulse numerator are passed to the limit. -/
theorem abs_reflectionNumerator_sub_quadratic_le
    {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {K A : ℝ}
    (hM : ∀ i j, ContDiff ℝ 4 (fun u => M u i j))
    (hEven : Function.Even M) (hzero : M 0 1 0 = 0)
    (hA : Tendsto (fun u => reflectionNumerator u (M u) / u ^ 2) (𝓝[≠] 0) (𝓝 A))
    (hjet : ∀ᶠ T in atTop, ∀ k : ℕ, k ≤ 4 → ∀ i j u, |u| ≤ 1 →
      |iteratedDeriv k (fun v => M v i j - N₀ T v i j) u| ≤ K)
    {u : ℝ} (hu : |u| ≤ 1) :
    |reflectionNumerator u (M u) - A * u ^ 2| ≤ (22 * K / 24) * u ^ 4 := by
  let g (T v : ℝ) := reflectionNumerator v (M v) - reflectionNumerator v (N₀ T v)
  have hN (T : ℝ) (hT : 0 ≤ T) (i j : Fin 2) :
      ContDiff ℝ 4 (fun v => N₀ T v i j) :=
    (contDiff_hillTransfer_entry continuous_limiting_pulse
      ((neg_nonpos.mpr hT).trans hT) i j).of_le (by simp)
  have hEvenN (T : ℝ) : Function.Even (N₀ T) :=
    hill_transfer_even continuous_limiting_pulse
  have hgEven (T : ℝ) : Function.Even (g T) := by
    intro v
    simp only [g, reflectionNumerator, hEven v, hEvenN T v, neg_sq]
  have hgC : ∀ᶠ T in atTop, ContDiff ℝ 4 (g T) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact ((hM 1 0).add ((contDiff_id.pow 2).mul (hM 0 1))).sub
      ((hN T hT 1 0).add ((contDiff_id.pow 2).mul (hN T hT 0 1)))
  have hgBound : ∀ᶠ T in atTop, ∀ v : ℝ, |v| ≤ 1 → |iteratedDeriv 4 (g T) v| ≤ 22 * K := by
    filter_upwards [eventually_ge_atTop (0 : ℝ), hjet] with T hT hjetT v hv
    exact abs_iteratedDeriv_four_reflectionNumerator_sub_le hM (hN T hT) hjetT hv
  have hgLim (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
      Tendsto (fun T => g T v) atTop (𝓝 (reflectionNumerator v (M v))) := by
    have hlim : Tendsto (fun T => reflectionNumerator v (N₀ T v)) atTop (𝓝 0) := by
      rcases hv.1.eq_or_lt with heq | hpos
      · subst v
        simpa only [reflectionNumerator_zero] using tendsto_limiting_pulse_lower_left_zero
      · exact tendsto_limiting_pulse_lower_left_add_sq_mul_upper_right hpos
    simpa only [sub_zero] using (tendsto_const_nhds.sub hlim :
      Tendsto (fun T => g T v) atTop (𝓝 (reflectionNumerator v (M v) - 0)))
  have hright {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
      |reflectionNumerator x (M x) - A * x ^ 2| ≤ (22 * K / 24) * x ^ 4 :=
    abs_sub_quadratic_le_of_tendsto_even (Eventually.of_forall hgEven)
      hgC hgBound hgLim ((reflectionNumerator_zero (M 0)).trans hzero)
      (hA.mono_left (nhdsGT_le_nhdsNE 0)) hx
  rcases le_or_gt 0 u with hpos | hneg
  · exact hright ⟨hpos, (abs_of_nonneg hpos ▸ hu)⟩
  · have h := hright (x := -u) ⟨(neg_pos.mpr hneg).le, (abs_of_neg hneg ▸ hu)⟩
    simpa only [reflectionNumerator, hEven u, neg_sq, show (-u) ^ 4 = u ^ 4 by ring] using h

/-- With equal diagonal entries, the regular reflection numerator's quartic
bound gives a cubic bound for the reflected traveling coefficient. -/
theorem norm_transferB_sub_linear_le
    {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {K A : ℝ}
    (hM : ∀ i j, ContDiff ℝ 4 (fun u => M u i j))
    (hEven : Function.Even M) (hzero : M 0 1 0 = 0)
    (hA : Tendsto (fun u => reflectionNumerator u (M u) / u ^ 2) (𝓝[≠] 0) (𝓝 A))
    (hjet : ∀ᶠ T in atTop, ∀ k : ℕ, k ≤ 4 → ∀ i j u, |u| ≤ 1 →
      |iteratedDeriv k (fun v => M v i j - N₀ T v i j) u| ≤ K)
    {u : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1) (hdiag : M u 0 0 = M u 1 1) :
    ‖transferB u (M u) - Complex.I * (A : ℂ) * (u : ℂ) / 2‖ ≤
      (22 * K / 48) * u ^ 3 := by
  have hbound := abs_reflectionNumerator_sub_quadratic_le hM hEven hzero hA hjet
    (u := u) (by simpa only [abs_of_pos hu] using hu₁)
  have heq :
      (2 * (u : ℂ)) * (transferB u (M u) - Complex.I * (A : ℂ) * (u : ℂ) / 2) =
        Complex.I * ((reflectionNumerator u (M u) - A * u ^ 2 : ℝ) : ℂ) := by
    rw [mul_sub, two_mul_frequency_mul_transfer_b hu.ne' hdiag,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  have hnorm := congrArg norm heq
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hu] at hnorm
  norm_num at hnorm
  apply (mul_le_mul_iff_right₀ (mul_pos zero_lt_two hu)).mp
  calc
    _ = |reflectionNumerator u (M u) - A * u ^ 2| := hnorm
    _ ≤ (22 * K / 24) * u ^ 4 := hbound
    _ = _ := by ring

end NLW

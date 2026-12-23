module

public import NLW.Radial.Reversion
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The differential defect of the finite radial branch -/

public section

open Filter
open scoped BigOperators ContDiff Topology

namespace NLW

private noncomputable def factorialSum (n : ℕ) (u : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), (i.factorial : ℝ) * u ^ i

private theorem hasDerivAt_factorialSum (n : ℕ) (u : ℝ) :
    HasDerivAt (factorialSum n)
      (∑ i ∈ Finset.range (n + 1), (i.factorial : ℝ) * (i * u ^ (i - 1))) u := by
  unfold factorialSum
  exact HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pow i u).const_mul (i.factorial : ℝ)

private theorem factorialSum_sub_one (n : ℕ) (u : ℝ) :
    factorialSum n u - 1 =
      u * factorialSum n u + u ^ 2 * deriv (factorialSum n) u -
        ((n + 1).factorial : ℝ) * u ^ (n + 1) := by
  have hshift : u * factorialSum n u + u ^ 2 * deriv (factorialSum n) u =
      ∑ i ∈ Finset.range (n + 1), ((i + 1).factorial : ℝ) * u ^ (i + 1) := by
    rw [(hasDerivAt_factorialSum n u).deriv, factorialSum,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases i with
    | zero => simp
    | succ i =>
      rw [Nat.factorial_succ (i + 1), Nat.cast_mul, Nat.cast_succ (i + 1),
        Nat.add_sub_cancel, pow_succ u (i + 1), pow_succ u i]
      ring
  rw [hshift]
  have hsum := Finset.sum_range_succ' (fun i ↦ (i.factorial : ℝ) * u ^ i) (n + 1)
  rw [Finset.sum_range_succ (fun i ↦ (i.factorial : ℝ) * u ^ i) (n + 1)] at hsum
  simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one] at hsum
  unfold factorialSum
  rw [eq_sub_iff_add_eq]
  calc
    (∑ i ∈ Finset.range (n + 1), (i.factorial : ℝ) * u ^ i) - 1 +
        ((n + 1).factorial : ℝ) * u ^ (n + 1) =
      ((∑ i ∈ Finset.range (n + 1), (i.factorial : ℝ) * u ^ i) +
        ((n + 1).factorial : ℝ) * u ^ (n + 1)) - 1 := by ring
    _ = _ := by rw [hsum, add_sub_cancel_right]

/-- A differentiable local fixed point through `z 0 = 1` satisfies the exact
differential defect identity near zero. The last factorial term is the reindexing remainder. -/
theorem eventually_radialSeries_branch_defect (n : ℕ) {z : ℝ → ℝ} (hz0 : z 0 = 1)
    (hz : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ z t)
    (hfix : ∀ᶠ t in 𝓝 (0 : ℝ), z t = radialSeries n t (z t)) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      (z t - 1) * (z t - t * deriv z t) - 2 * t * z t =
        -((n + 1).factorial : ℝ) * (2 * t / z t) ^ (n + 1) * (z t - t * deriv z t) := by
  have hne0 : z 0 ≠ 0 := hz0 ▸ one_ne_zero
  have hne := (hz.self_of_nhds.continuousAt).eventually_ne hne0
  let u (t : ℝ) := 2 * t / z t
  have hbranch : z =ᶠ[𝓝 (0 : ℝ)] fun t ↦ factorialSum n (u t) := hfix
  filter_upwards [hz, hne, eventually_eventually_nhds.mpr hbranch] with t hzt hnt hlocal
  have hlocalEq : z =ᶠ[𝓝 t] factorialSum n ∘ u := hlocal
  let B := z t - t * deriv z t
  change (z t - 1) * B - 2 * t * z t =
    -((n + 1).factorial : ℝ) * u t ^ (n + 1) * B
  have hu : HasDerivAt u (2 * B / z t ^ 2) t := by
    have hnum : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (2 : ℝ)
    convert hnum.fun_div hzt.hasDerivAt hnt using 1
    dsimp [B]
    ring
  have hSdiff := (hasDerivAt_factorialSum n (u t)).differentiableAt.hasDerivAt
  have hz' : deriv z t = deriv (factorialSum n) (u t) * (2 * B / z t ^ 2) :=
    ((hSdiff.comp t hu).congr_of_eventuallyEq hlocalEq).deriv
  have hS := factorialSum_sub_one n (u t)
  have hvalue : z t = factorialSum n (u t) := hlocalEq.eq_of_nhds
  rw [← hvalue] at hS
  have hfirst : u t * z t * B = 2 * t * B := by
    dsimp [u]
    rw [div_mul_cancel₀ _ hnt]
  have hsecond : u t ^ 2 * deriv (factorialSum n) (u t) * B = 2 * t ^ 2 * deriv z t := by
    rw [hz']
    dsimp [u]
    field_simp [hnt]
  rw [hS, sub_mul, add_mul, hfirst, hsecond]
  dsimp [B]
  ring

/-- All derivatives of the finite radial branch defect through degree `n` vanish at zero.
The local branch only needs `n + 1` continuous derivatives. -/
theorem iteratedDeriv_radialSeries_branch_defect_eq_zero (n : ℕ) {z : ℝ → ℝ}
    (hz0 : z 0 = 1) (hz : ContDiffAt ℝ ((n : ℕ∞ω) + 1) z 0)
    (hfix : ∀ᶠ t in 𝓝 (0 : ℝ), z t = radialSeries n t (z t)) {m : ℕ} (hm : m ≤ n) :
    iteratedDeriv m (fun t ↦ (z t - 1) * (z t - t * deriv z t) - 2 * t * z t) 0 = 0 := by
  have hz1 : ContDiffAt ℝ 1 z 0 := hz.of_le (le_add_self)
  have hdiff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ z t :=
    (hz1.eventually (by simp)).mono fun _ ht ↦ ht.differentiableAt one_ne_zero
  let g (t : ℝ) := -((n + 1).factorial : ℝ) * (2 / z t) ^ (n + 1) * (z t - t * deriv z t)
  have hfactor : (fun t ↦ (z t - 1) * (z t - t * deriv z t) - 2 * t * z t) =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ t ^ (n + 1) * g t := by
    filter_upwards [eventually_radialSeries_branch_defect n hz0 hdiff hfix] with t ht
    rw [ht, show 2 * t / z t = t * (2 / z t) by rw [mul_comm (2 : ℝ) t, mul_div_assoc]]
    dsimp [g]
    rw [mul_pow]
    ring
  have hmn : (m : ℕ∞ω) ≤ n := by exact_mod_cast hm
  have hzm : ContDiffAt ℝ (m : ℕ∞ω) z 0 := hz.of_le (hmn.trans le_self_add)
  have hz'm : ContDiffAt ℝ (m : ℕ∞ω) (deriv z) 0 :=
    hz.derivWithin (add_le_add_left hmn 1)
  have hg : ContDiffAt ℝ (m : ℕ∞ω) g 0 := by
    have hdiv : ContDiffAt ℝ (m : ℕ∞ω) (fun t ↦ 2 / z t) 0 :=
      contDiffAt_const.div hzm (hz0 ▸ one_ne_zero)
    exact (contDiffAt_const.mul (hdiv.pow _)).mul (hzm.sub (contDiffAt_id.mul hz'm))
  have hpow : ContDiffAt ℝ (m : ℕ∞ω) (fun t : ℝ ↦ t ^ (n + 1)) 0 := contDiffAt_id.pow _
  rw [hfactor.iteratedDeriv_eq m, iteratedDeriv_fun_mul hpow hg]
  apply Finset.sum_eq_zero
  intro i hi
  have hi' : i ≠ n + 1 := by
    have hil : i < m + 1 := Finset.mem_range.mp hi
    exact ne_of_lt (hil.trans_le (Nat.succ_le_succ hm))
  simp only [iteratedDeriv_fun_pow_zero, ite_eq_right hi', Nat.cast_zero, mul_zero, zero_mul]

end NLW

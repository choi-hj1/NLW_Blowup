module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # One-sided derivative interpolation on real intervals -/

public section

open Set
open scoped ContDiff

namespace NLW

/-- A uniform bound on a function and its second derivative controls its first derivative
at the left endpoint of an interval. The two mean value steps use differentiability on
the interval for the function and its first derivative. -/
theorem abs_deriv_le_of_bounds {f : ℝ → ℝ} {x h A B : ℝ} (hh : 0 < h)
    (hf : DifferentiableOn ℝ f (Icc x (x + h)))
    (hdf : DifferentiableOn ℝ (deriv f) (Icc x (x + h)))
    (hA : ∀ y ∈ Icc x (x + h), |f y| ≤ A)
    (hB : ∀ y ∈ Icc x (x + h), |deriv (deriv f) y| ≤ B) :
    |deriv f x| ≤ 2 * A / h + h * B := by
  have hx : x < x + h := lt_add_of_pos_right x hh
  obtain ⟨c, hc, hdc⟩ :=
    exists_deriv_eq_slope f hx hf.continuousOn (hf.mono Ioo_subset_Icc_self)
  have hcsubset : Icc x c ⊆ Icc x (x + h) := fun _ hy =>
    ⟨hy.1, hy.2.trans hc.2.le⟩
  obtain ⟨d, hd, hdd⟩ := exists_deriv_eq_slope (deriv f) hc.1
    (hdf.continuousOn.mono hcsubset) (hdf.mono (Ioo_subset_Icc_self.trans hcsubset))
  have hdmem : d ∈ Icc x (x + h) := hcsubset (Ioo_subset_Icc_self hd)
  have hsecant : |deriv f c| ≤ 2 * A / h := by
    rw [hdc, add_sub_cancel_left, abs_div, abs_of_pos hh]
    apply div_le_div_of_nonneg_right _ hh.le
    calc
      |f (x + h) - f x| ≤ |f (x + h)| + |f x| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (f (x + h)) (-f x)
      _ ≤ A + A := add_le_add (hA _ ⟨hx.le, le_rfl⟩) (hA _ ⟨le_rfl, hx.le⟩)
      _ = 2 * A := (two_mul A).symm
  have hdiff : |deriv f x - deriv f c| ≤ h * B := by
    have hdist : 0 < c - x := sub_pos.mpr hc.1
    have heq : deriv f c - deriv f x = deriv (deriv f) d * (c - x) :=
      ((eq_div_iff hdist.ne').mp hdd).symm
    rw [abs_sub_comm, heq, abs_mul, abs_of_pos hdist]
    calc
      |deriv (deriv f) d| * (c - x) ≤ |deriv (deriv f) d| * h :=
        mul_le_mul_of_nonneg_left
          ((sub_le_iff_le_add).mpr (by simpa only [add_comm] using hc.2.le)) (abs_nonneg _)
      _ ≤ B * h := mul_le_mul_of_nonneg_right (hB d hdmem) hh.le
      _ = h * B := mul_comm _ _
  calc
    |deriv f x| = |(deriv f x - deriv f c) + deriv f c| := by rw [sub_add_cancel]
    _ ≤ |deriv f x - deriv f c| + |deriv f c| := abs_add_le _ _
    _ ≤ h * B + 2 * A / h := add_le_add hdiff hsecant
    _ = 2 * A / h + h * B := add_comm _ _

/-- For a function of class C^(n+2) on an open neighborhood of the interval,
bounds on derivatives of orders n and n+2 control the derivative of order n+1
at the left endpoint. -/
theorem abs_iteratedDeriv_succ_le_of_bounds {f : ℝ → ℝ} {s : Set ℝ}
    {n : ℕ} {x h A B : ℝ} (hh : 0 < h) (hs : IsOpen s)
    (hsub : Icc x (x + h) ⊆ s) (hf : ContDiffOn ℝ (↑(n + 2) : ℕ∞ω) f s)
    (hA : ∀ y ∈ Icc x (x + h), |iteratedDeriv n f y| ≤ A)
    (hB : ∀ y ∈ Icc x (x + h), |iteratedDeriv (n + 2) f y| ≤ B) :
    |iteratedDeriv (n + 1) f x| ≤ 2 * A / h + h * B := by
  have hdiff (m : ℕ) (hm : m < n + 2) : DifferentiableOn ℝ (iteratedDeriv m f) s :=
    (hf.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr hm) hs.uniqueDiffOn).congr
      (iteratedDerivWithin_of_isOpen hs).symm
  have hn : n < n + 2 := Nat.lt_succ_of_lt (Nat.lt_succ_self n)
  have hn' : n + 1 < n + 2 := Nat.lt_succ_self (n + 1)
  rw [iteratedDeriv_succ]
  refine abs_deriv_le_of_bounds hh ((hdiff n hn).mono hsub) ?_ hA ?_
  · rw [← iteratedDeriv_succ]
    exact (hdiff (n + 1) hn').mono hsub
  · simpa only [show n + 2 = (n + 1) + 1 from rfl, iteratedDeriv_succ] using hB

/-- On an interval with a C² open neighborhood, a uniform bound on the function
and on its second derivative controls the first derivative at the left endpoint. -/
theorem abs_deriv_le_of_contDiffOn_of_bounds {f : ℝ → ℝ} {s : Set ℝ}
    {x h A B : ℝ} (hh : 0 < h) (hs : IsOpen s)
    (hsub : Icc x (x + h) ⊆ s) (hf : ContDiffOn ℝ 2 f s)
    (hA : ∀ y ∈ Icc x (x + h), |f y| ≤ A)
    (hB : ∀ y ∈ Icc x (x + h), |deriv (deriv f) y| ≤ B) :
    |deriv f x| ≤ 2 * A / h + h * B := by
  have hf₂ : ContDiffOn ℝ (↑(0 + 2 : ℕ) : ℕ∞ω) f s := hf
  have hA₀ : ∀ y ∈ Icc x (x + h), |iteratedDeriv 0 f y| ≤ A := by
    simpa only [iteratedDeriv_zero] using hA
  have hB₂ : ∀ y ∈ Icc x (x + h), |iteratedDeriv (0 + 2) f y| ≤ B := by
    simpa only [show 0 + 2 = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_zero] using hB
  simpa only [Nat.zero_add, iteratedDeriv_one] using
    abs_iteratedDeriv_succ_le_of_bounds hh hs hsub hf₂ hA₀ hB₂

end NLW

module

public import NLW.Radial.Differentiated
public import NLW.Radial.Reversion

import NLW.Radial.Asymptotic
import NLW.Radial.Coherent
import NLW.Radial.InverseBranch
import NLW.Radial.Sample
import NLW.Radial.Taylor
import NLW.Radial.Truncation

/-! # Common radial coefficients and the finite implicit branches -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

private theorem eventually_radial_sample_sub_taylor_le
    {Y : ℝ → ℝ} (hY : ∀ᶠ ε : ℝ in 𝓝[>] 0, IsRadialSample ε (Y ε))
    (n : ℕ) {r : ℝ} (hr : 0 < r) {z : ℝ → ℝ}
    (hz : ContDiffOn ℝ ∞ z (Ioo (-r) r))
    (hfix : ∀ t, |t| < r → 0 < z t ∧ z t = radialSeries n t (z t)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      |Y ε - radialTaylorValue (fun i => iteratedDeriv i z 0 / (i.factorial : ℝ)) n
        (ε ^ 2)| ≤ C * (ε ^ 2) ^ (n + 1) := by
  have hzAt : ContDiffAt ℝ ∞ z 0 :=
    hz.contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hr, hr⟩)
  obtain ⟨B, s, hB, hs, hTaylor⟩ :=
    exists_taylor_bound_of_contDiffAt n (contDiffAt_infty.mp hzAt (n + 1))
  let A : ℝ := 1 + ((n + 1).factorial : ℝ) * 2 ^ (2 * n + 3)
  have hA : 0 ≤ A := add_nonneg zero_le_one
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _))
  refine ⟨A + B, add_nonneg hA hB.le, ?_⟩
  have htend : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  filter_upwards [hY, htend.eventually (Iio_mem_nhds (lt_min hr hs)),
    eventually_radial_expansion n (ℓ := 1) (D := 8 / 1) (c := 1)
      zero_lt_one le_rfl zero_lt_one] with ε hsample hsmall hexp
  obtain ⟨α, v, hα, hαhalf, hround, hlog, _, hv, hcompare, hκ, hy, _⟩ := hsample
  simp only [mul_one] at hexp
  obtain ⟨_, hprod, _, hR, herr⟩ := hexp α hα hαhalf hround hlog v hv hcompare 1 hκ
  have ht : 0 ≤ ε ^ 2 := sq_nonneg ε
  obtain ⟨hzpos, hzfix⟩ :=
    hfix (ε ^ 2) (by rw [abs_of_nonneg ht]; exact (lt_min_iff.mp hsmall).1)
  have hdefect := abs_radialSeries_defect_le n zero_lt_one hprod.le herr
  rw [← hy, mul_one] at hdefect
  have hbranch := abs_sub_le_radialSeries_defects n ht hzpos
    (hy ▸ mul_pos zero_lt_one hR)
  rw [← hzfix, sub_self, abs_zero, add_zero] at hbranch
  have hpoly := hTaylor (ε ^ 2) ⟨ht, (lt_min_iff.mp hsmall).2.le⟩
  simp only [radialTaylorValue, div_eq_inv_mul]
  calc
    _ ≤ |Y ε - z (ε ^ 2)| + |z (ε ^ 2) - _| := abs_sub_le _ _ _
    _ ≤ A * (ε ^ 2) ^ (n + 1) + B * (ε ^ 2) ^ (n + 1) :=
      add_le_add (hbranch.trans hdefect) hpoly
    _ = _ := (add_mul _ _ _).symm

/-- One coefficient sequence gives the full uniform radial expansion at every order.
Through each finite truncation it also equals the normalized Taylor coefficients of a
smooth positive fixed point of that truncation. -/
theorem exists_common_radial_series_with_taylor_coefficients :
    ∃ c : ℕ → ℝ, c 0 = 1 ∧ c 1 = 2 ∧
      (∀ m j : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ ℓ k₀ : ℝ, 0 < ℓ → 0 < k₀ →
          ∀ᶠ ε : ℝ in 𝓝[>] 0,
            let L := ε ^ 2 * ℓ
            ∀ α : ℝ, 0 < α → α < 1 / 2 →
              |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
              |Real.log (1 / (α * L)) - 1 / ε| ≤ α →
              ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v →
                (∀ t : ℝ, 0 < t →
                  DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
                    ((1 - (1 + 2 * α) * (v t) ^ 2) / (1 - (v t) ^ 2)) * deriv v t =
                      2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) →
                (∀ t : ℝ, 0 < t →
                  (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) →
                ∀ κ ∈ Icc k₀ (8 * radialCut ε),
                  let f := fun k => k * radialRatio α L v (radialXi α L k) -
                    radialTaylorValue c j (L * k)
                  |radialLogDeriv m f κ| ≤ C * (L * κ) ^ (j + 1) ∧
                    |f κ| ≤ C * (L * κ) ^ (j + 1)) ∧
      ∀ n : ℕ, ∃ r : ℝ, 0 < r ∧ ∃ z : ℝ → ℝ,
        z 0 = 1 ∧ ContDiffOn ℝ ∞ z (Ioo (-r) r) ∧
          (∀ t, |t| < r → 0 < z t ∧ z t = radialSeries n t (z t) ∧
            ∀ y, |y - 1| < r → y = radialSeries n t y → z t = y) ∧
          ∀ i ≤ n, c i = iteratedDeriv i z 0 / (i.factorial : ℝ) := by
  obtain ⟨Y, hY⟩ := exists_eventually_radial_sample
  choose d D _ hD hest using eventually_radial_differentiated_polynomial
  have hlead : ∀ᶠ ε : ℝ in 𝓝[>] 0, |Y ε - (1 + 2 * ε ^ 2)| ≤ 195 * (ε ^ 2) ^ 2 := by
    filter_upwards [hY] with ε hε
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hError⟩ := hε
    exact hError
  have happr (m j : ℕ) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      |Y ε - radialTaylorValue (d m j) j (ε ^ 2)| ≤ D m j * (ε ^ 2) ^ (j + 1) := by
    filter_upwards [hY, hest m j 1 1 zero_lt_one zero_lt_one] with ε hε hεEst
    obtain ⟨α, v, hα, hαhalf, hround, hlog, hvs, hv, hcompare, hκ, hy, _⟩ := hε
    simp only [mul_one] at hεEst
    rw [hy]
    simpa only [mul_one] using (hεEst α hα hαhalf hround hlog v hvs hv hcompare 1 hκ).2
  obtain ⟨c, hc₀, hc₁, hcoherent⟩ := exists_coherent_radialTaylorValue_coefficients hlead
    (fun j => ⟨d 0 j, D 0 j, hD 0 j, happr 0 j⟩)
  refine ⟨c, hc₀, hc₁, ?_, ?_⟩
  · intro m j
    refine ⟨D m j, hD m j, ?_⟩
    have heq : radialTaylorValue (d m j) j = radialTaylorValue c j :=
      radialTaylorValue_congr le_rfl (hcoherent j (d m j) (D m j) (hD m j) (happr m j))
    simpa only [heq] using hest m j
  · intro n
    obtain ⟨r, hr, z, hz0, hz, hfix⟩ := exists_smooth_radialSeries_fixed_point n
    obtain ⟨C, hC, hTaylor⟩ :=
      eventually_radial_sample_sub_taylor_le hY n hr hz (fun t ht =>
        ⟨(hfix t ht).1, (hfix t ht).2.1⟩)
    exact ⟨r, hr, z, hz0, hz, hfix, fun i hi => (hcoherent n _ C hC hTaylor i hi).symm⟩

end NLW

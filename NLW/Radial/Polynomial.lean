module

public import NLW.Radial.Asymptotic
public import NLW.Radial.InverseBranch
import NLW.Radial.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Polynomial reversion of the uniform radial expansion -/

public section

open Filter Set
open scoped BigOperators ContDiff Topology

namespace NLW

/-- The coefficients obtained from the smooth fixed point control every positive approximate
fixed point with the stated radial expansion error. The coefficients and parameter
interval are independent of the error constant. -/
theorem exists_radial_polynomial_bound (n : ℕ) :
    ∃ (c : ℕ → ℝ) (d : ℝ), c 0 = 1 ∧ 0 < d ∧
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧
        ∀ κ R L : ℝ, 0 < κ → 0 < R → 0 < L → 1 ≤ κ * R → L * κ < d →
          |κ - radialExpansion (2 * L) n R| ≤ A * L ^ (n + 1) / R ^ (n + 2) →
          |κ * R - ∑ i ∈ Finset.range (n + 1), c i * (L * κ) ^ i| ≤
            C * (L * κ) ^ (n + 1) := by
  obtain ⟨ε, hε, z, hz0, hzsmooth, hzfix⟩ := exists_smooth_radialSeries_fixed_point n
  have hzAt : ContDiffAt ℝ ∞ z 0 :=
    hzsmooth.contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε, hε⟩)
  obtain ⟨c, B, r, hc, hB, hr, hTaylor⟩ := exists_normalized_taylor_bound hz0 hzAt n
  refine ⟨c, min ε r, hc, lt_min hε hr, fun A hA ↦ ⟨A + B, add_pos hA hB, ?_⟩⟩
  intro κ R L hκ hR hL hκR ht hfin
  have htpos : 0 < L * κ := mul_pos hL hκ
  obtain ⟨hzpos, hfix, _⟩ :=
    hzfix (L * κ) (by simpa only [abs_of_pos htpos] using (lt_min_iff.mp ht).1)
  have hdefect := abs_radialSeries_defect_le n hκ hκR hfin
  have hbranch := abs_sub_le_radialSeries_defects n htpos.le hzpos (mul_pos hκ hR)
  rw [← hfix, sub_self, abs_zero, add_zero] at hbranch
  have hpoly := hTaylor (L * κ) htpos (lt_min_iff.mp ht).2
  calc
    _ ≤ |κ * R - z (L * κ)| +
        |z (L * κ) - ∑ i ∈ Finset.range (n + 1), c i * (L * κ) ^ i| := abs_sub_le _ _ _
    _ ≤ A * (L * κ) ^ (n + 1) + B * (L * κ) ^ (n + 1) :=
      add_le_add (hbranch.trans hdefect) hpoly
    _ = (A + B) * (L * κ) ^ (n + 1) := (add_mul _ _ _).symm

/-- At each fixed order the radial expansion yields a polynomial in `L * κ`,
uniformly over the admissible profiles and the interval up to the cutoff. -/
theorem eventually_radial_polynomial (n : ℕ) :
    ∃ (c : ℕ → ℝ) (C : ℝ), c 0 = 1 ∧ 0 < C ∧
      ∀ ℓ k₀ : ℝ, 0 < ℓ → 0 < k₀ →
        ∀ᶠ ε : ℝ in 𝓝[>] 0,
          let L := ε ^ 2 * ℓ
          ∀ α : ℝ, 0 < α → α < 1 / 2 →
            |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
            |Real.log (1 / (α * L)) - 1 / ε| ≤ α →
            ∀ v : ℝ → ℝ,
              (∀ t : ℝ, 0 < t →
                DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
                  ((1 - (1 + 2 * α) * (v t) ^ 2) / (1 - (v t) ^ 2)) * deriv v t =
                    2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) →
              (∀ t : ℝ, 0 < t →
                (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) →
              ∀ κ ∈ Icc k₀ (8 * radialCut ε),
                let ξ := radialXi α L κ
                let R := radialRatio α L v ξ
                0 < ξ ∧ 1 < κ * R ∧ κ * R ≤ 257 ∧ 0 < R ∧
                  |κ * R - ∑ i ∈ Finset.range (n + 1), c i * (L * κ) ^ i| ≤
                    C * (L * κ) ^ (n + 1) := by
  obtain ⟨c, d, hc, hd, hbound⟩ := exists_radial_polynomial_bound n
  let A := 1 + ((n + 1).factorial : ℝ) * 2 ^ (2 * n + 3)
  have hA : 0 < A := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _))
  obtain ⟨C, hC, hpoly⟩ := hbound A hA
  refine ⟨c, C, hc, hC, ?_⟩
  intro ℓ k₀ hℓ hk₀
  have hcut : Tendsto (fun ε : ℝ ↦ (ε ^ 2 * ℓ) * (8 * radialCut ε))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero, mul_left_comm] using (tendsto_sq_mul_radialCut_zero ℓ).const_mul 8
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  filter_upwards [hpos, hcut.eventually (Iio_mem_nhds hd),
    eventually_radial_expansion n hℓ (le_refl (8 / ℓ)) hk₀] with ε hε hsmall hexp
  intro L α hα hαhalf hround hlog v hv hcompare κ hκ
  let ξ := radialXi α L κ
  let R := radialRatio α L v ξ
  have hL : 0 < L := mul_pos (pow_pos hε _) hℓ
  obtain ⟨hξ, hprod, hupp, hR, herr⟩ := hexp α hα hαhalf hround hlog v hv hcompare κ hκ
  have hlt : L * κ < d := (mul_le_mul_of_nonneg_left hκ.2 hL.le).trans_lt hsmall
  refine ⟨hξ, hprod, ?_, hR, hpoly κ R L (hk₀.trans_le hκ.1) hR hL hprod.le hlt herr⟩
  convert hupp using 1
  field_simp [hℓ.ne']
  ring

end NLW

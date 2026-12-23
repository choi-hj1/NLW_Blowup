module

public import NLW.Radial.LogDerivative
public import NLW.Radial.SeriesJet
import NLW.Radial.InterpolateSeries
import NLW.Radial.Principal
import NLW.Radial.SmoothRatio
import NLW.Radial.WindowBounds
import NLW.Radial.WindowValue

/-! # Uniform differentiated radial expansions -/

public section

open Filter Set
open scoped BigOperators ContDiff Topology

namespace NLW

private theorem radialLogDeriv_eventuallyEq (m : ℕ) {f g : ℝ → ℝ} {x : ℝ}
    (h : f =ᶠ[𝓝 x] g) : radialLogDeriv m f =ᶠ[𝓝 x] radialLogDeriv m g := by
  induction m with
  | zero => simpa only [radial_log_deriv_zero] using h
  | succ m ih =>
    filter_upwards [eventually_eventually_nhds.mpr ih] with r hr
    rw [radial_log_deriv_succ, radial_log_deriv_succ, EventuallyEq.deriv_eq hr]

/-- Each logarithmic derivative of the radial product has a uniform expansion
through the prescribed order on the full scaled interval. The same polynomial
also approximates the undifferentiated product with the same remainder bound. -/
theorem eventually_radial_differentiated_polynomial (m j : ℕ) :
    ∃ (c : ℕ → ℝ) (C : ℝ), c 0 = 1 ∧ 0 ≤ C ∧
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
                  |f κ| ≤ C * (L * κ) ^ (j + 1) := by
  obtain ⟨N, hN, hinterp⟩ := exists_interpolated_radial_series_bound m j
  obtain ⟨c, A, hc, hA, hwindow⟩ := eventually_radial_polynomial_on_window N m
  obtain ⟨B, hB, hrough⟩ := exists_eventually_radial_window_bounds m
  obtain ⟨C, hC, hseries⟩ := hinterp c A B hA.le hB
  let D := ∑ i ∈ Finset.range (N + 1), |c i * (-2 * (i : ℝ)) ^ (0 : ℕ)|
  refine ⟨c, max C (A + D), hc, hC.trans (le_max_left _ _), ?_⟩
  intro ℓ k₀ hℓ hk₀
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  filter_upwards [hpos, hwindow ℓ k₀ hℓ hk₀, hrough hℓ hk₀,
    eventually_radial_principal hℓ hk₀] with ε hε hwin hroughε hprincipal
  intro L α hα hαhalf hround hlog v hvs hv hcompare κ hκ
  let ξ := radialXi α L κ
  let k := radialKappa α L
  let y := fun s => k s * radialRatio α L v s
  let t := L * κ
  let f := fun r => r * radialRatio α L v (radialXi α L r) - radialTaylorValue c j (L * r)
  let g := fun s => y s - radialTaylorValue c j (L * k s)
  have hL : 0 < L := mul_pos (pow_pos hε _) hℓ
  have hκpos : 0 < κ := hk₀.trans_le hκ.1
  have hξ : 0 < ξ := (hprincipal α hα hαhalf hround hlog v hv hcompare κ hκ).1
  have hkξ : k ξ = κ := radialKappa_radialXi hα hL hκpos
  have hkξmem : k ξ ∈ Icc k₀ (8 * radialCut ε) := hkξ ▸ hκ
  obtain ⟨hτ, hsmall⟩ := hwin α hα hαhalf hround hlog v hv hcompare ξ hξ hkξmem
  have hτeq : L * k ξ = t := congrArg (L * ·) hkξ
  have htpow : 0 ≤ t ^ (j + 1) := pow_nonneg (mul_pos hL hκpos).le _
  have hsmallDer := hseries hα hL hvs ξ hτ.1 hτ.2 hsmall
    (hroughε α hα hαhalf hround hlog v hv hcompare ξ hξ hkξmem)
  change |iteratedDeriv m g ξ| ≤ C * (L * k ξ) ^ (j + 1) at hsmallDer
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_radial_kappa_mul_ratio hα hL hvs).sub (contDiff_radial_taylor_sum α L c j)
  have heq : f =ᶠ[𝓝 κ] fun r => g (radialXi α L r) := by
    filter_upwards [Ioi_mem_nhds hκpos] with r hr
    have hkr : k (radialXi α L r) = r := radialKappa_radialXi hα hL hr
    simp only [f, g, y, hkr]
  change |radialLogDeriv m f κ| ≤ max C (A + D) * t ^ (j + 1) ∧
    |f κ| ≤ max C (A + D) * t ^ (j + 1)
  constructor
  · rw [(radialLogDeriv_eventuallyEq m heq).eq_of_nhds]
    exact (abs_radial_log_deriv_comp_radial_xi_le m hα hL hg hκpos).trans
      ((hsmallDer.trans_eq (by rw [hτeq])).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) htpow))
  · rw [heq.eq_of_nhds]
    have htail := abs_iteratedDeriv_radialTaylorValue_sub_le c 0 (Nat.le_of_succ_le hN)
      (α := α) (L := L) (ξ := ξ) ⟨hτ.1.le, hτ.2⟩
    simp only [iteratedDeriv_zero] at htail
    change |radialTaylorValue c N (L * k ξ) - radialTaylorValue c j (L * k ξ)| ≤
      D * (L * k ξ) ^ (j + 1) at htail
    have hval := hsmall ξ ⟨le_rfl, le_add_of_nonneg_right (Nat.cast_nonneg m)⟩
    have hval' : |y ξ - radialTaylorValue c N (L * k ξ)| ≤ A * (L * k ξ) ^ (j + 1) :=
      hval.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hτ.1.le hτ.2 hN) hA.le)
    calc
      |g ξ| ≤ |y ξ - radialTaylorValue c N (L * k ξ)| +
          |radialTaylorValue c N (L * k ξ) - radialTaylorValue c j (L * k ξ)| := abs_sub_le _ _ _
      _ ≤ A * (L * k ξ) ^ (j + 1) + D * (L * k ξ) ^ (j + 1) := add_le_add hval' htail
      _ = (A + D) * t ^ (j + 1) := by rw [hτeq, add_mul]
      _ ≤ max C (A + D) * t ^ (j + 1) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) htpow

end NLW

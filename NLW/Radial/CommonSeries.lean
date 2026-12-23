module

public import NLW.Radial.Differentiated

import NLW.Radial.Coherent
import NLW.Radial.Sample
import NLW.Radial.Truncation

/-! # A common coefficient sequence for the radial expansion -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

/-- One sequence of coefficients works in every truncation and every
logarithmic derivative estimate. Its first two coefficients are `1` and `2`. -/
theorem exists_common_radial_series :
    ∃ c : ℕ → ℝ, c 0 = 1 ∧ c 1 = 2 ∧
      ∀ m j : ℕ, ∃ C : ℝ, 0 ≤ C ∧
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
  refine ⟨c, hc₀, hc₁, fun m j => ⟨D m j, hD m j, ?_⟩⟩
  have heq : radialTaylorValue (d m j) j = radialTaylorValue c j :=
    radialTaylorValue_congr le_rfl (hcoherent j (d m j) (D m j) (hD m j) (happr m j))
  simpa only [heq] using hest m j

end NLW

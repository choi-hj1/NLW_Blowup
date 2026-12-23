module

public import NLW.Radial.Polynomial
public import NLW.Radial.SeriesJet

import NLW.Radial.JetBox
import NLW.Radial.ScaleBounds
import NLW.Radial.Window

/-! # The radial Taylor bound on a fixed forward interval -/

public section

open Filter Set
open scoped Topology

namespace NLW

/-- The radial polynomial error is uniformly bounded on a fixed forward interval
by a power of the scaled radial coordinate at its initial point. -/
theorem eventually_radial_polynomial_on_window (N m : ℕ) :
    ∃ (c : ℕ → ℝ) (A : ℝ), c 0 = 1 ∧ 0 < A ∧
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
              ∀ ξ : ℝ, 0 < ξ → radialKappa α L ξ ∈ Icc k₀ (8 * radialCut ε) →
                L * radialKappa α L ξ ∈ Ioc 0 1 ∧
                ∀ s ∈ Icc ξ (ξ + (m : ℝ)),
                  |radialKappa α L s * radialRatio α L v s -
                    radialTaylorValue c N (L * radialKappa α L s)| ≤
                    A * (L * radialKappa α L ξ) ^ N := by
  obtain ⟨c, A, hc, hA, hpoly⟩ := eventually_radial_polynomial N
  refine ⟨c, A, hc, hA, fun ℓ k₀ hℓ hk₀ => ?_⟩
  have hmin := mul_pos hk₀ (Real.exp_pos (-2 * (m : ℝ)))
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  filter_upwards [hpos, hpoly ℓ _ hℓ hmin,
    eventually_mul_lt_of_mem_Ioc_radialCut hℓ zero_lt_one] with ε hε hvalue hsmall
  intro L α hα hhalf hround hlog v hv hcompare ξ _hξ hκ
  have hL : 0 < L := mul_pos (pow_pos hε _) hℓ
  have hτpos : 0 < L * radialKappa α L ξ := mul_radial_kappa_pos hα hL
  have hτle : L * radialKappa α L ξ ≤ 1 := (hsmall _ ⟨hk₀.trans_le hκ.1, hκ.2⟩).le
  refine ⟨⟨hτpos, hτle⟩, fun s hs => ?_⟩
  have hκs := radial_kappa_mem_Icc_on_window hα hL hκ hs
  have hτs := (mul_radial_kappa_bounds_on_window hα hL hs).2
  have hτspos : 0 < L * radialKappa α L s := mul_radial_kappa_pos hα hL
  have herr := (hvalue α hα hhalf hround hlog v hv hcompare _ hκs).2.2.2.2
  rw [radialXi_radialKappa hα hL s] at herr
  change |radialKappa α L s * radialRatio α L v s -
    radialTaylorValue c N (L * radialKappa α L s)| ≤ A * (L * radialKappa α L s) ^ (N + 1) at herr
  exact herr.trans (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ hτspos.le hτs (N + 1)).trans
      (pow_le_pow_of_le_one hτpos.le hτle (Nat.le_succ N))) hA.le)

end NLW

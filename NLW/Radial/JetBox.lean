module

public import NLW.Radial.JetCurve
public import NLW.Radial.Principal

import NLW.Radial.ScaleBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Uniform confinement of the radial jet curve -/

public section

open Filter Set
open scoped Topology

namespace NLW

/-- The logarithmic change of coordinate recovers the original radius. -/
theorem radialXi_radialKappa {α L : ℝ} (hα : 0 < α) (hL : 0 < L) (ξ : ℝ) :
    radialXi α L (radialKappa α L ξ) = ξ := by
  have hInj : Function.Injective (radialKappa α L) :=
    (show StrictAnti (radialKappa α L) from fun _ _ h => by
      unfold radialKappa
      exact div_lt_div_of_pos_right
        (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left h (by norm_num))) (mul_pos hα hL)).injective
  exact hInj (radialKappa_radialXi hα hL (radial_kappa_pos hα hL))

/-- A quadratic error for the product `κ * R` places the rescaled coordinates
in the box for the jet field. -/
theorem radial_jet_mem_box {α t y : ℝ} (hα : 0 ≤ α) (ht : 0 < t)
    (htSmall : t ≤ 1 / 195) (hαSmall : α ≤ t ^ 2)
    (hy : |y - (1 + 2 * t)| ≤ 195 * t ^ 2) :
    (t, α / t, (y - 1) / t) ∈ radialJetBox := by
  have herror : 195 * t ^ 2 ≤ t := by
    calc
      195 * t ^ 2 = (195 * t) * t := by ring
      _ ≤ 1 * t := mul_le_mul_of_nonneg_right (by linarith only [htSmall]) ht.le
      _ = t := one_mul _
  have htBox : t ≤ 1 / 16 := htSmall.trans (by norm_num)
  have hb : α / t ≤ 1 := by
    apply (div_le_iff₀ ht).mpr
    rw [one_mul]
    exact hαSmall.trans (by linarith only [herror, sq_nonneg t])
  obtain ⟨hlo, hhi⟩ := abs_le.mp hy
  have hzLo : 1 ≤ (y - 1) / t := by
    apply (le_div_iff₀ ht).mpr
    linarith only [hlo, herror]
  have hzHi : (y - 1) / t ≤ 3 := by
    apply (div_le_iff₀ ht).mpr
    linarith only [hhi, herror]
  exact ⟨⟨ht.le, div_nonneg hα ht.le, hzLo⟩, ⟨htBox, hb, hzHi⟩⟩

/-- On the annulus of scaled coordinates the entire radial jet curve stays
in the compact box for all sufficiently small positive `ε`. -/
theorem eventually_radial_jet_box {ℓ c : ℝ} (hℓ : 0 < ℓ) (hc : 0 < c) :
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
          (∀ t : ℝ, 0 < t → (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) →
          ∀ ξ : ℝ, radialKappa α L ξ ∈ Icc c (8 * radialCut ε) →
            radialJetCurve α L v ξ ∈ radialJetBox := by
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  filter_upwards [hpos, eventually_radial_principal hℓ hc,
    eventually_rounded_radial_scale_bounds hℓ hc (B := 257) (by norm_num),
    eventually_mul_lt_of_mem_Ioc_radialCut hℓ (d := 1 / 195) (by norm_num)] with
    ε hε hprincipal hscales hcut
  intro L α hα hαhalf hround hlog v hv hcompare ξ hmem
  let κ := radialKappa α L ξ
  let R := radialRatio α L v ξ
  let t := L * κ
  have hL : 0 < L := mul_pos (pow_pos hε _) hℓ
  have hκ : 0 < κ := hc.trans_le hmem.1
  have ht : 0 < t := mul_pos hL hκ
  have hInv : radialXi α L κ = ξ := radialXi_radialKappa hα hL ξ
  have hp := hprincipal α hα hαhalf hround hlog v hv hcompare κ hmem
  dsimp only at hp
  rw [hInv] at hp
  obtain ⟨_, _, hProd, hR, hRadius, _⟩ := hp
  have hαSmall : α ≤ t ^ 2 := by
    rw [show t ^ 2 = L ^ 2 * κ ^ 2 by dsimp [t]; ring]
    exact (hscales α hα hround κ R hmem.1 hR hProd).2
  have hy : |κ * R - (1 + 2 * t)| ≤ 195 * t ^ 2 := by
    have heq : κ * R - (1 + 2 * t) = κ * (R - (1 / κ + 2 * L)) := by
      rw [mul_sub, mul_add, mul_one_div_cancel hκ.ne']
      dsimp [t]
      ring
    rw [heq, abs_mul, abs_of_pos hκ]
    calc
      _ ≤ κ * (195 * L ^ 2 * κ) := mul_le_mul_of_nonneg_left hRadius hκ.le
      _ = _ := by dsimp [t]; ring
  exact radial_jet_mem_box hα.le ht (hcut κ ⟨hκ, hmem.2⟩).le hαSmall hy

end NLW

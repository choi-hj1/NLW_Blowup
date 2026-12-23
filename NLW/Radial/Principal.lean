module

public import NLW.Radial.Asymptotic
public import NLW.Radial.Center
public import NLW.Radial.Leading
public import NLW.Radial.ScaleLimit

import NLW.Radial.ScaleBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Principal radial estimates -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

private theorem radial_principal_of_two_expansions {α κ L R : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hL : 0 < L) (hR : 0 < R) (hκR : 1 ≤ κ * R)
    (hscale : α * κ * R ≤ 1 / 2) (hαsmall : α ≤ L ^ 2 * κ ^ 2)
    (hκsmall : L * κ ≤ 1 / 327)
    (h₀ : |κ - radialExpansion (2 * L) 0 R| ≤ 9 * L / R ^ 2)
    (h₁ : |κ - radialExpansion (2 * L) 1 R| ≤ 65 * L ^ 2 / R ^ 3) :
    |R - (1 / κ + 2 * L)| ≤ 195 * L ^ 2 * κ ∧
      |radialP α κ R - 2 * L * κ ^ 2| ≤ 327 * L ^ 2 * κ ^ 3 ∧
      L * κ ^ 2 ≤ radialP α κ R ∧ radialP α κ R ≤ 3 * L * κ ^ 2 := by
  have hRadius := (radial_leading_bounds_of_expansion hκ hL hR hκR h₀ h₁).1
  have hCoeff := abs_radialP_sub_leading_le_of_expansion hα hκ hL hR hκR
    hscale hαsmall h₀ h₁
  norm_num [max_def] at hRadius hCoeff
  have hError : 327 * L ^ 2 * κ ^ 3 ≤ L * κ ^ 2 := by
    calc
      _ = (327 * (L * κ)) * (L * κ ^ 2) := by ring
      _ ≤ 1 * (L * κ ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith only [hκsmall]) (mul_nonneg hL.le (sq_nonneg _))
      _ = _ := one_mul _
  have ⟨hlo, hhi⟩ := abs_le.mp (hCoeff.trans hError)
  exact ⟨by simpa only [one_div] using hRadius, hCoeff,
    by linarith only [hlo], by linarith only [hhi]⟩

/-- The leading radius and principal coefficient estimates are uniform on the
scaled interval and over all rounded parameters and admissible slopes. -/
theorem eventually_radial_principal {ℓ c : ℝ} (hℓ : 0 < ℓ) (hc : 0 < c) :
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
          ∀ κ ∈ Icc c (8 * radialCut ε),
            let ξ := radialXi α L κ
            let R := radialRatio α L v ξ
            0 < ξ ∧ 1 < κ * R ∧ κ * R ≤ 257 ∧ 0 < R ∧
              |R - (1 / κ + 2 * L)| ≤ 195 * L ^ 2 * κ ∧
              |radialP α κ R - 2 * L * κ ^ 2| ≤ 327 * L ^ 2 * κ ^ 3 ∧
              L * κ ^ 2 ≤ radialP α κ R ∧ radialP α κ R ≤ 3 * L * κ ^ 2 := by
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  filter_upwards [hpos, eventually_radial_expansion 0 hℓ (D := 8 / ℓ) le_rfl hc,
    eventually_radial_expansion 1 hℓ (D := 8 / ℓ) le_rfl hc,
    eventually_rounded_radial_scale_bounds hℓ hc (B := 257) (by norm_num),
    eventually_mul_lt_of_mem_Ioc_radialCut hℓ (d := 1 / 327) (by norm_num)] with
    ε hε he₀ he₁ hscales hcut
  intro L α hα hαhalf hround hlog v hv hcompare κ hκmem
  let ξ := radialXi α L κ
  let R := radialRatio α L v ξ
  have hL : 0 < L := mul_pos (pow_pos hε _) hℓ
  have hκ : 0 < κ := hc.trans_le hκmem.1
  obtain ⟨hξ, hκR, hκRhi, hR, h₀⟩ := he₀ α hα hαhalf hround hlog v hv hcompare κ hκmem
  obtain ⟨_, _, _, _, h₁⟩ := he₁ α hα hαhalf hround hlog v hv hcompare κ hκmem
  have hκRbound : κ * R ≤ 257 := hκRhi.trans_eq (by
    field_simp [hℓ.ne']
    ring)
  obtain ⟨hscale, hαsmall⟩ := hscales α hα hround κ R hκmem.1 hR hκRbound
  have hκsmall : L * κ ≤ 1 / 327 := (hcut κ ⟨hκ, hκmem.2⟩).le
  have hb₀ : |κ - radialExpansion (2 * L) 0 R| ≤ 9 * L / R ^ 2 := by
    norm_num at h₀
    exact h₀
  have hb₁ : |κ - radialExpansion (2 * L) 1 R| ≤ 65 * L ^ 2 / R ^ 3 := by
    norm_num at h₁
    exact h₁
  exact ⟨hξ, hκR, hκRbound, hR,
    radial_principal_of_two_expansions hα hκ hL hR hκR.le hscale hαsmall hκsmall hb₀ hb₁⟩

/-- A rounded odd exponent and a smooth regular radial graph attain the
principal estimates. The graph is normalized at the radius where the scaled
coordinate is one. -/
theorem eventually_exists_regular_radial_principal {ℓ c : ℝ} (hℓ : 0 < ℓ) (hc : 0 < c) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let L := ε ^ 2 * ℓ
      ∃ p : ℕ, Odd p ∧ 5 < p ∧ |(p : ℝ) - (1 + 2 * L * Real.exp (1 / ε))| ≤ 1 ∧
        let α : ℝ := 2 / ((p : ℝ) - 1)
        0 < α ∧ α < 1 / 2 ∧ |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 ∧
          0 < α * L ∧ α * L < 1 ∧ |Real.log (1 / (α * L)) - 1 / ε| ≤ α ∧
          ∃ v g : ℝ → ℝ,
            ContDiff ℝ ∞ v ∧ Function.Odd v ∧ v 0 = 0 ∧
            deriv v 0 = 2 * (1 - α) / 3 ∧
            (∀ t, t ≠ 0 → HasDerivAt v (radialField α t (v t)) t) ∧
            (∀ t : ℝ, 0 < t → 0 < v t ∧ v t < 1 - α ∧
              ((1 - (1 + 2 * α) * (v t) ^ 2) / (1 - (v t) ^ 2)) * deriv v t =
                2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t) ∧
              0 < deriv v t ∧ deriv v t ≤ 2 * (1 - v t) ∧
              (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) ∧
            ContDiff ℝ ∞ g ∧ Function.Even g ∧ deriv g = v ∧
            g (radialXi α L 1) = radialXi α L 1 ∧
            ∀ κ ∈ Icc c (8 * radialCut ε),
              let ξ := radialXi α L κ
              let R := radialRatio α L v ξ
              0 < ξ ∧ 1 < κ * R ∧ κ * R ≤ 257 ∧ 0 < R ∧
                |R - (1 / κ + 2 * L)| ≤ 195 * L ^ 2 * κ ∧
                |radialP α κ R - 2 * L * κ ^ 2| ≤ 327 * L ^ 2 * κ ^ 3 ∧
                L * κ ^ 2 ≤ radialP α κ R ∧ radialP α κ R ≤ 3 * L * κ ^ 2 := by
  filter_upwards [eventually_exists_odd_radial_scale_exponent hℓ,
    eventually_radial_principal hℓ hc] with ε hscale hprincipal
  intro L
  obtain ⟨p, hpOdd, hp, hpRound, hα, hαhalf, hround, hscalePos, hscaleLt, hlog⟩ := hscale
  obtain ⟨v, hv, hvOdd, hvZero, hvDerivZero, hvField, hvBounds⟩ :=
    exists_regular_radial_slope hα (hαhalf.trans (by norm_num))
  obtain ⟨g, hg, hgEven, hgDeriv, hgNorm, _⟩ :=
    exists_normalized_even_primitive hv hvOdd (radialXi (2 / ((p : ℝ) - 1)) L 1)
  refine ⟨p, hpOdd, hp, hpRound, hα, hαhalf, hround, hscalePos, hscaleLt, hlog,
    v, g, hv, hvOdd, hvZero, hvDerivZero, hvField, hvBounds, hg, hgEven, hgDeriv, hgNorm, ?_⟩
  apply hprincipal _ hα hαhalf hround hlog v
  · intro t ht
    obtain ⟨hvPos, hvLt, hvEq, hvDeriv, _⟩ := hvBounds t ht
    exact ⟨(hv.differentiable (by simp)).differentiableAt, hvPos, hvLt, hvDeriv, hvEq⟩
  · intro t ht
    exact (hvBounds t ht).2.2.2.2.2

end NLW

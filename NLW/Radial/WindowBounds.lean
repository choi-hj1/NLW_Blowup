module

public import NLW.Radial.JetBounds
public import NLW.Radial.JetBox

import NLW.Radial.Window
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Uniform derivative bounds on radial windows -/

public section

open Filter Set
open scoped Topology

namespace NLW

/-- On a window of length `m` the first `m + 1` radius derivatives, as well as
the value, are controlled by the inverse powers of the initial scale `L * κ`.
The bound depends only on the chosen order. -/
theorem exists_eventually_radial_window_bounds (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {ℓ c : ℝ}, 0 < ℓ → 0 < c →
      ∀ᶠ ε : ℝ in 𝓝[>] 0,
        let L := ε ^ 2 * ℓ
        ∀ α : ℝ, 0 < α → α < 1 / 2 →
          |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
          |Real.log (1 / (α * L)) - 1 / ε| ≤ α →
          ∀ v : ℝ → ℝ,
            (∀ x : ℝ, 0 < x →
              DifferentiableAt ℝ v x ∧ 0 < v x ∧ v x < 1 - α ∧ 0 < deriv v x ∧
                ((1 - (1 + 2 * α) * (v x) ^ 2) / (1 - (v x) ^ 2)) * deriv v x =
                  2 * (1 - α) - 2 * v x * (Real.cosh x / Real.sinh x)) →
            (∀ x : ℝ, 0 < x → (1 - α) * radialReference x ≤ v x ∧ v x ≤ radialReference x) →
            ∀ ξ : ℝ, 0 < ξ → radialKappa α L ξ ∈ Icc c (8 * radialCut ε) →
              ∀ i : ℕ, i ≤ m + 1 → ∀ s ∈ Icc ξ (ξ + (m : ℝ)),
                |iteratedDeriv i (fun u => radialKappa α L u * radialRatio α L v u) s| ≤
                  B / (L * radialKappa α L ξ) ^ i := by
  choose C hC hbound using exists_bound_radial_weighted_iteratedDeriv
  let E := Real.exp (-2 * (m : ℝ))
  have hE : 0 < E := Real.exp_pos _
  let B := ∑ i ∈ Finset.range (m + 2), C i / E ^ i
  have hNonneg (i : ℕ) : 0 ≤ C i / E ^ i := div_nonneg (hC i) (pow_nonneg hE.le _)
  refine ⟨B, Finset.sum_nonneg (fun i _ => hNonneg i), ?_⟩
  intro ℓ c hℓ hc
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  filter_upwards [hpos, eventually_radial_jet_box hℓ (mul_pos hc hE)] with ε hε hbox
  intro L α hα hαhalf hround hlog v hv hcompare ξ hξ hκξ i hi s hs
  let κ := radialKappa α L
  let y := fun u => κ u * radialRatio α L v u
  let t := fun u => L * κ u
  have hL : 0 < L := mul_pos (pow_pos hε _) hℓ
  have hsPos : 0 < s := hξ.trans_le hs.1
  have htξ : 0 < t ξ := mul_pos hL (radial_kappa_pos hα hL)
  have hκs := radial_kappa_mem_Icc_on_window hα hL hκξ hs
  have htsLo : t ξ * E ≤ t s := (mul_radial_kappa_bounds_on_window hα hL hs).1
  have hts : 0 < t s := mul_radial_kappa_pos hα hL
  have hbox_s := hbox α hα hαhalf hround hlog v hv hcompare s hκs
  have hweighted : |(t s) ^ i * iteratedDeriv i y s| ≤ C i :=
    hbound i hα hL hsPos hv hbox_s
  rw [abs_mul, abs_of_pos (pow_pos hts i), mul_comm] at hweighted
  have htPow : (t ξ * E) ^ i ≤ (t s) ^ i :=
    pow_le_pow_left₀ (mul_pos htξ hE).le htsLo i
  have hCi : C i / E ^ i ≤ B :=
    Finset.single_le_sum (fun j _ => hNonneg j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  calc
    |iteratedDeriv i y s| ≤ C i / (t s) ^ i := (le_div_iff₀ (pow_pos hts i)).mpr hweighted
    _ ≤ C i / (t ξ * E) ^ i :=
      div_le_div_of_nonneg_left (hC i) (pow_pos (mul_pos htξ hE) i) htPow
    _ = (C i / E ^ i) / (t ξ) ^ i := by rw [mul_pow, div_div, mul_comm (E ^ i)]
    _ ≤ B / (t ξ) ^ i := div_le_div_of_nonneg_right hCi (pow_nonneg htξ.le _)

end NLW

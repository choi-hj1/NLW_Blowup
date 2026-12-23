module

public import NLW.Radial.Interior
public import NLW.Radial.InteriorEvolution
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Uniform interior slope and deficit estimates -/

public section

open Filter Set
open scoped ContDiff Interval Topology

namespace NLW

/-- Each positive-order derivative of the radial slope on the interior interval
is bounded by the slope deficit times `C / ε^(4*n)`. The constant depends
only on the order and the fixed scale parameter. -/
theorem eventually_radial_interior_iteratedDeriv_le (n : ℕ) (hn : 0 < n)
    {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let L := ε ^ 2 * ℓ
      let K := radialCut ε
      ∀ α : ℝ, 0 < α → α < 1 / 2 →
        |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
        |Real.log (1 / (α * L)) - 1 / ε| ≤ α →
        ∀ v : ℝ → ℝ, v 0 = 0 → ContDiff ℝ ∞ v →
          (∀ t : ℝ, 0 < t →
            DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
              ((1 - (1 + 2 * α) * (v t) ^ 2) / (1 - (v t) ^ 2)) * deriv v t =
                2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) →
          (∀ t : ℝ, 0 < t → (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) →
          let ξc := radialXi α L K
          ∀ s ∈ Icc 1 (ξc + 1),
            |iteratedDeriv n v s| ≤ C * (1 - v s) / ε ^ (4 * n) := by
  obtain ⟨C, hC, hbound⟩ := exists_bound_interior_deficit_iteratedDeriv_of_comparison n
  let a := Real.exp (-2) * ℓ
  have ha : 0 < a := mul_pos (Real.exp_pos _) hℓ
  refine ⟨C / a ^ (2 * n), div_nonneg hC (pow_nonneg ha.le _), ?_⟩
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  filter_upwards [hpos, tendsto_radialCut_atTop.eventually_ge_atTop 1,
    eventually_radial_interior_coefficient hℓ] with ε hε hK hcoeff
  intro L K α hα hαhalf hround hlog v hv₀ hvs hv hcompare ξc s hs
  let t := Real.exp (-2) * L
  have ht : 0 < t := mul_pos (Real.exp_pos _) (mul_pos (pow_pos hε _) hℓ)
  have hα₁ : α < 1 := hαhalf.trans (by norm_num)
  have hspos : 0 < s := zero_lt_one.trans_le hs.1
  obtain ⟨_, hvpos, hvupper, _, _⟩ := hv s hspos
  have htA : t ≤ radialA α (v s) :=
    (le_mul_of_one_le_right ht.le hK).trans
      ((hcoeff α hα hαhalf hround hlog v hv₀ hvs hv hcompare).2 s ⟨hspos.le, hs.2⟩)
  have ht₁ : t ≤ 1 := htA.trans (radial_coefficient_bounds hα hα₁ hvpos.le hvupper.le).2
  have hODE : ∀ᶠ x in 𝓝 s, 0 < x ∧ DifferentiableAt ℝ v x ∧ 0 < v x ∧ v x < 1 - α ∧
      radialA α (v x) * deriv v x = 2 * (1 - α) - 2 * v x * (Real.cosh x / Real.sinh x) := by
    filter_upwards [Ioi_mem_nhds hspos] with x hx
    obtain ⟨hd, hp, hu, _, he⟩ := hv x hx
    exact ⟨hx, hd, hp, hu, he⟩
  have hd := hbound hα hα₁ ht ht₁ hs.1 (hcompare s hspos).2 htA hODE
  rw [iteratedDeriv_const_sub hn (1 : ℝ), iteratedDeriv_neg, abs_neg] at hd
  have hscale : t ^ (2 * n) = a ^ (2 * n) * ε ^ (4 * n) := by
    rw [show t = a * ε ^ 2 by dsimp [t, a, L]; ring, mul_pow, ← pow_mul]
    congr 2
    omega
  calc
    _ ≤ C * (1 - v s) / t ^ (2 * n) := hd
    _ = (C / a ^ (2 * n)) * (1 - v s) / ε ^ (4 * n) := by
      rw [hscale, ← div_div, div_mul_eq_mul_div₀]

/-- The integrated slope deficit from the axis to the cutoff radius is
eventually bounded by seventeen. -/
theorem eventually_integral_radial_deficit_to_cut_le {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let L := ε ^ 2 * ℓ
      ∀ α : ℝ, 0 < α → α < 1 / 2 →
        |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
        |Real.log (1 / (α * L)) - 1 / ε| ≤ α →
        ∀ v : ℝ → ℝ, ContinuousOn v (Ici 0) →
          (∀ x > 0, (1 - α) * radialReference x ≤ v x) →
          (∫ x in (0 : ℝ)..radialXi α L (radialCut ε), 1 - v x) ≤ 17 := by
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hlt : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1 := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  have hcut := (tendsto_sq_mul_radialCut_zero ℓ).eventually (Iio_mem_nhds zero_lt_one)
  filter_upwards [hpos, hlt, hcut, eventually_radial_cut_radius_mul_le hℓ]
    with ε hε hεlt hsmall hscale
  intro L α hα hαhalf hround hlog v hv hcompare
  let K := radialCut ε
  let ξc := radialXi α L K
  have hL : 0 < L := mul_pos (pow_pos hε _) hℓ
  have hK : 0 < K := radialCut_pos hε
  have hExp : Real.exp (-2 * ξc) = α * L * K := by
    rw [← mul_radial_kappa_eq_exp hα.ne' hL.ne', radialKappa_radialXi hα hL hK]
  have hα₁ : α ≤ 1 := hαhalf.le.trans (by norm_num)
  have hαLK : α * L * K < 1 := by
    rw [mul_assoc]
    exact (mul_le_of_le_one_left (mul_pos hL hK).le hα₁).trans_lt hsmall
  have hξc : 0 < ξc := by
    have hneg := Real.exp_lt_one_iff.mp (hExp.trans_lt hαLK)
    linarith only [hneg]
  exact integral_radial_deficit_to_cut_le hα hv hcompare hξc.le
    ((hscale α hα hαhalf hround hlog).trans hεlt.le)

end NLW

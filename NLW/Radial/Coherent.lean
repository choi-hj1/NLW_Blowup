module

public import NLW.Radial.SeriesJet

import NLW.Radial.CoefficientUnique
import NLW.Radial.Truncation
import Mathlib.Tactic.NormNum

/-! # Coherence of radial Taylor coefficients across truncations -/

public section

open Filter Set
open scoped Topology

namespace NLW

/-- Two approximations to the same function with remainders of the same order
have the same coefficients through that order. -/
theorem radialTaylorValue_coeff_eq_of_eventually_approx_sq {Y : ℝ → ℝ}
    {c d : ℕ → ℝ} {n : ℕ} {A B : ℝ}
    (hc : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      |Y ε - radialTaylorValue c n (ε ^ 2)| ≤ A * (ε ^ 2) ^ (n + 1))
    (hd : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      |Y ε - radialTaylorValue d n (ε ^ 2)| ≤ B * (ε ^ 2) ^ (n + 1)) :
    ∀ i ≤ n, c i = d i := by
  apply radialTaylorValue_coeff_eq_of_eventually_abs_sub_le_sq (C := A + B)
  filter_upwards [hc, hd] with ε hce hde
  calc
    _ ≤ |radialTaylorValue c n (ε ^ 2) - Y ε| + |Y ε - radialTaylorValue d n (ε ^ 2)| :=
      abs_sub_le _ _ _
    _ ≤ A * (ε ^ 2) ^ (n + 1) + B * (ε ^ 2) ^ (n + 1) :=
      add_le_add ((abs_sub_comm _ _).le.trans hce) hde
    _ = _ := (add_mul _ _ _).symm

private theorem exists_eventually_radialTaylorValue_truncation_sq
    {Y : ℝ → ℝ} {c : ℕ → ℝ} {n m : ℕ} {A : ℝ} (hmn : m ≤ n) (hA : 0 ≤ A)
    (h : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      |Y ε - radialTaylorValue c n (ε ^ 2)| ≤ A * (ε ^ 2) ^ (n + 1)) :
    ∃ B ≥ 0, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      |Y ε - radialTaylorValue c m (ε ^ 2)| ≤ B * (ε ^ 2) ^ (m + 1) := by
  obtain ⟨B, hB, hbound⟩ := exists_radialTaylorValue_truncation_bound c hmn hA
  refine ⟨B, hB, ?_⟩
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [h, hpos, hsmall] with ε hε hεpos hεsmall
  exact hbound (Y ε) (ε ^ 2) ⟨pow_pos hεpos _, pow_le_one₀ hεpos.le hεsmall.le⟩ hε

/-- Every finite radial Taylor approximation uses the same coefficients at all
orders it contains. The quadratic leading estimate fixes the first two. -/
theorem exists_coherent_radialTaylorValue_coefficients {Y : ℝ → ℝ}
    (hlead : ∀ᶠ ε : ℝ in 𝓝[>] 0, |Y ε - (1 + 2 * ε ^ 2)| ≤ 195 * (ε ^ 2) ^ 2)
    (hexists : ∀ j : ℕ, ∃ (c : ℕ → ℝ) (C : ℝ), 0 ≤ C ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0,
        |Y ε - radialTaylorValue c j (ε ^ 2)| ≤ C * (ε ^ 2) ^ (j + 1)) :
    ∃ a : ℕ → ℝ, a 0 = 1 ∧ a 1 = 2 ∧
      ∀ (j : ℕ) (c : ℕ → ℝ) (C : ℝ), 0 ≤ C →
        (∀ᶠ ε : ℝ in 𝓝[>] 0,
          |Y ε - radialTaylorValue c j (ε ^ 2)| ≤ C * (ε ^ 2) ^ (j + 1)) →
        ∀ i ≤ j, c i = a i := by
  choose d D hD hd using hexists
  let a : ℕ → ℝ := fun i => d i i
  have hagree (j : ℕ) (c : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
      (hc : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        |Y ε - radialTaylorValue c j (ε ^ 2)| ≤ C * (ε ^ 2) ^ (j + 1)) :
      ∀ i ≤ j, c i = a i := by
    intro i hi
    obtain ⟨B, _, htrunc⟩ := exists_eventually_radialTaylorValue_truncation_sq hi hC hc
    exact radialTaylorValue_coeff_eq_of_eventually_approx_sq htrunc (hd i) i le_rfl
  let b : ℕ → ℝ := fun i => if i = 0 then 1 else 2
  have hb (ε : ℝ) : radialTaylorValue b 1 (ε ^ 2) = 1 + 2 * ε ^ 2 := by
    norm_num [radialTaylorValue, Finset.sum_range_succ, b]
  have hleading : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      |Y ε - radialTaylorValue b 1 (ε ^ 2)| ≤ 195 * (ε ^ 2) ^ (1 + 1) := by
    simpa only [hb] using hlead
  have hbase := hagree 1 b 195 (by norm_num) hleading
  exact ⟨a, (hbase 0 (by decide)).symm, (hbase 1 le_rfl).symm, hagree⟩

end NLW

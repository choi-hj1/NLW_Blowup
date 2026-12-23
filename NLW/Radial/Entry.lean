module

public import NLW.Radial.ScaleLimit
public import NLW.Radial.Comparison
public import NLW.Radial.Field
import NLW.Radial.Decay
import NLW.Radial.Estimates
import NLW.Radial.Paste
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Radial entry bounds at the large kappa section -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

/-- The logarithmic radius at the entry section, where L is epsilon squared
times ell and kappa is D divided by epsilon. -/
@[expose] noncomputable def radialEntryXi (α ℓ D ε : ℝ) : ℝ :=
  Real.log (1 / (α * (ε ^ 2 * ℓ) * (D / ε))) / 2

private theorem two_mul_radialEntryXi {α ℓ D ε : ℝ} (hα : 0 < α) (hℓ : 0 < ℓ)
    (hD : 0 < D) (hε : 0 < ε) :
    2 * radialEntryXi α ℓ D ε = Real.log (1 / (α * (ε ^ 2 * ℓ))) - Real.log (D / ε) := by
  have hL : 0 < ε ^ 2 * ℓ := mul_pos (pow_pos hε _) hℓ
  have hκ : 0 < D / ε := div_pos hD hε
  have hden : 0 < α * (ε ^ 2 * ℓ) := mul_pos hα hL
  unfold radialEntryXi
  rw [Real.log_div one_ne_zero (mul_pos hden hκ).ne',
    Real.log_mul hden.ne' hκ.ne', Real.log_div one_ne_zero hden.ne', Real.log_one]
  ring

/-- The exponential at the logarithmic entry radius gives the exact entry scale. -/
theorem exp_neg_two_mul_radialEntryXi {α ℓ D ε : ℝ} (hα : 0 < α) (hℓ : 0 < ℓ)
    (hD : 0 < D) (hε : 0 < ε) :
    Real.exp (-2 * radialEntryXi α ℓ D ε) = α * (ε ^ 2 * ℓ) * (D / ε) := by
  have hden : 0 < α * (ε ^ 2 * ℓ) * (D / ε) :=
    mul_pos (mul_pos hα (mul_pos (pow_pos hε _) hℓ)) (div_pos hD hε)
  unfold radialEntryXi
  rw [show -2 * (Real.log (1 / (α * (ε ^ 2 * ℓ) * (D / ε))) / 2) =
      -Real.log (1 / (α * (ε ^ 2 * ℓ) * (D / ε))) by ring,
    Real.log_div one_ne_zero hden.ne', Real.log_one, zero_sub, neg_neg, Real.exp_log hden]

private theorem tendsto_mul_log_radialEntry_kappa {D : ℝ} (hD : 0 < D) :
    Tendsto (fun ε : ℝ ↦ ε * Real.log (D / ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hId : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hlog : Tendsto (fun ε : ℝ ↦ ε * Real.log ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.rpow_one, mul_comm] using
      (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one)
  have hdiff : Tendsto (fun ε : ℝ ↦ ε * Real.log D - ε * Real.log ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_mul, sub_zero] using (hId.mul_const (Real.log D)).sub hlog
  refine hdiff.congr' ?_
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  filter_upwards [hpos] with ε hε
  rw [Real.log_div hD.ne' hε.ne', mul_sub]

/-- The entry radius satisfies epsilon times xi tending to one half, uniformly
over all positive alpha below one half with the stated logarithmic rounding error. -/
theorem eventually_abs_mul_radialEntryXi_sub_half_lt {ℓ D : ℝ} (hℓ : 0 < ℓ) (hD : 0 < D)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ α : ℝ, 0 < α → α < 1 / 2 →
      |Real.log (1 / (α * (ε ^ 2 * ℓ))) - 1 / ε| ≤ α →
      |ε * radialEntryXi α ℓ D ε - 1 / 2| < δ := by
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < δ :=
    nhdsWithin_le_nhds (Iio_mem_nhds hδ)
  have hlog := (Metric.tendsto_nhds.mp (tendsto_mul_log_radialEntry_kappa hD)) δ hδ
  filter_upwards [hpos, hsmall, hlog] with ε hε hεδ hκ
  intro α hα hαhalf hround
  have hκ' : |ε * Real.log (D / ε)| < δ := by
    simpa only [Real.dist_eq, sub_zero] using hκ
  have herror : |ε * (Real.log (1 / (α * (ε ^ 2 * ℓ))) - 1 / ε)| < δ := by
    rw [abs_mul, abs_of_pos hε]
    exact (mul_le_mul_of_nonneg_left hround hε.le).trans_lt
      ((mul_le_of_le_one_right hε.le (hαhalf.le.trans (by norm_num))).trans_lt hεδ)
  have hcenter : ε * radialEntryXi α ℓ D ε - 1 / 2 =
      (ε * (Real.log (1 / (α * (ε ^ 2 * ℓ))) - 1 / ε) - ε * Real.log (D / ε)) / 2 := by
    have hXi := congrArg (ε * ·) (two_mul_radialEntryXi hα hℓ hD hε)
    have hinv : ε * (1 / ε) = 1 := mul_one_div_cancel hε.ne'
    linarith only [hXi, hinv]
  rw [hcenter, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  have htri := abs_sub_le (ε * (Real.log (1 / (α * (ε ^ 2 * ℓ))) - 1 / ε)) 0
    (ε * Real.log (D / ε))
  simp only [sub_zero, zero_sub, abs_neg] at htri
  linarith only [htri, herror, hκ']

/-- For every sufficiently large fixed D, the entry slope has a deficit
comparable to alpha. The normalized ratio has a uniform upper bound at order
epsilon and leaves at least half of the entry kappa in the characteristic gap. -/
theorem eventually_radial_entry_bounds {ℓ D : ℝ} (hℓ : 0 < ℓ) (hDlarge : 8 / ℓ ≤ D) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ α : ℝ, 0 < α → α < 1 / 2 →
      |Real.log (1 / (α * (ε ^ 2 * ℓ))) - 1 / ε| ≤ α →
      let ξ := radialEntryXi α ℓ D ε
      let κ := D / ε
      1 ≤ ξ ∧ ∀ w : ℝ, (1 - α) * radialReference ξ ≤ w → w ≤ radialReference ξ →
        let R := (1 - w) / (α * κ)
        (ℓ * D / 4) * α ≤ 1 - w ∧ 1 - w ≤ (1 + 32 * ℓ * D) * α ∧
        ℓ * ε / 4 ≤ R ∧ R ≤ (32 * ℓ + 1 / D) * ε ∧ κ / 2 ≤ κ - 1 / R := by
  have hD : 0 < D := (div_pos (by norm_num : (0 : ℝ) < 8) hℓ).trans_le hDlarge
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1 / 4 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [hpos, hsmall,
    eventually_abs_mul_radialEntryXi_sub_half_lt hℓ hD (by norm_num : (0 : ℝ) < 1 / 4)]
    with ε hε hεsmall hcenter
  intro α hα hαhalf hround
  let ξ := radialEntryXi α ℓ D ε
  let κ := D / ε
  let C := α * ℓ * D
  have hC : 0 < C := mul_pos (mul_pos hα hℓ) hD
  have hκ : 0 < κ := div_pos hD hε
  have hden : 0 < α * κ := mul_pos hα hκ
  obtain ⟨hξlo, hξhi⟩ := abs_lt.mp (hcenter α hα hαhalf hround)
  change -(1 / 4 : ℝ) < ε * ξ - 1 / 2 at hξlo
  change ε * ξ - 1 / 2 < 1 / 4 at hξhi
  have hscaledLo : 1 / 4 ≤ ε * (1 + ξ) := by linarith only [hξlo, hε]
  have hscaledHi : ε * (1 + ξ) ≤ 2 := by linarith only [hξhi, hεsmall]
  have hξ : 1 ≤ ξ := by
    apply le_of_mul_le_mul_left _ hε
    linarith only [hξlo, hεsmall]
  refine ⟨hξ, ?_⟩
  intro w hwlo hwhi
  let R := (1 - w) / (α * κ)
  have hExp : Real.exp (-2 * ξ) = C * ε := by
    rw [exp_neg_two_mul_radialEntryXi hα hℓ hD hε]
    dsimp only [C]
    field_simp [hε.ne']
  obtain ⟨hDecayLo, hDecayHi⟩ := one_sub_radial_reference_bounds hξ
  change (1 + ξ) * Real.exp (-2 * ξ) ≤ 1 - radialReference ξ at hDecayLo
  change 1 - radialReference ξ ≤ 16 * (1 + ξ) * Real.exp (-2 * ξ) at hDecayHi
  have hLo : (ℓ * D / 4) * α ≤ 1 - w := calc
    _ = C * (1 / 4) := by dsimp only [C]; ring
    _ ≤ C * (ε * (1 + ξ)) := mul_le_mul_of_nonneg_left hscaledLo hC.le
    _ = (1 + ξ) * Real.exp (-2 * ξ) := by rw [hExp]; ring
    _ ≤ 1 - radialReference ξ := hDecayLo
    _ ≤ 1 - w := sub_le_sub_left hwhi 1
  have hRef : α * radialReference ξ ≤ α :=
    mul_le_of_le_one_right hα.le (radialReference_lt_one (by linarith only [hξ])).le
  have hHi : 1 - w ≤ (1 + 32 * ℓ * D) * α := calc
    _ ≤ 1 - radialReference ξ + α := by linarith only [hwlo, hRef]
    _ ≤ 16 * (1 + ξ) * Real.exp (-2 * ξ) + α := add_le_add_left hDecayHi α
    _ = (16 * C) * (ε * (1 + ξ)) + α := by rw [hExp]; ring
    _ ≤ (16 * C) * 2 + α :=
      add_le_add_left (mul_le_mul_of_nonneg_left hscaledHi
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hC.le)) α
    _ = _ := by dsimp only [C]; ring
  have hRlo : ℓ * ε / 4 ≤ R := by
    apply (le_div_iff₀ hden).2
    calc
      _ = (ℓ * D / 4) * α := by dsimp only [κ]; field_simp [hε.ne']
      _ ≤ _ := hLo
  have hRhi : R ≤ (32 * ℓ + 1 / D) * ε := by
    apply (div_le_iff₀ hden).2
    calc
      _ ≤ (1 + 32 * ℓ * D) * α := hHi
      _ = _ := by dsimp only [κ]; field_simp [hε.ne', hD.ne']; ring
  have hRpos : 0 < R := (div_pos (mul_pos hℓ hε) (by norm_num : (0 : ℝ) < 4)).trans_le hRlo
  have htwo : (2 : ℝ) ≤ ℓ * D / 4 := by
    have hlarge := (div_le_iff₀ hℓ).mp hDlarge
    linarith only [hlarge]
  have hgap : 1 / R ≤ κ / 2 := by
    apply (div_le_iff₀ hRpos).2
    have hdef2 := (mul_le_mul_of_nonneg_right htwo hα.le).trans hLo
    calc
      1 = (κ / 2 * (2 * α)) / (α * κ) := by field_simp [hα.ne', hκ.ne']
      _ ≤ (κ / 2 * (1 - w)) / (α * κ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdef2
          (div_nonneg hκ.le (by norm_num))) hden.le
      _ = κ / 2 * R := mul_div_assoc _ _ _
  refine ⟨hLo, hHi, hRlo, hRhi, ?_⟩
  change κ / 2 ≤ κ - 1 / R
  linarith only [hgap]

/-- The rounded odd exponent and the regular radial solution realize the
entry bounds at the exact logarithmic radius. -/
theorem eventually_exists_radial_entry_profile {ℓ D : ℝ} (hℓ : 0 < ℓ) (hDlarge : 8 / ℓ ≤ D) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∃ (p : ℕ) (v : ℝ → ℝ), Odd p ∧ 5 < p ∧
      let L := ε ^ 2 * ℓ
      let α := 2 / ((p : ℝ) - 1)
      let ξ := radialEntryXi α ℓ D ε
      let κ := D / ε
      let R := (1 - v ξ) / (α * κ)
      0 < α ∧ α < 1 / 2 ∧ α * L < 1 ∧
      ContDiff ℝ ∞ v ∧ Function.Odd v ∧ v 0 = 0 ∧ deriv v 0 = 2 * (1 - α) / 3 ∧
      (∀ x > 0, 0 < v x ∧ v x < 1 - α ∧ HasDerivAt v (radialField α x (v x)) x) ∧
      1 ≤ ξ ∧ Real.exp (-2 * ξ) = α * L * κ ∧
      (ℓ * D / 4) * α ≤ 1 - v ξ ∧ 1 - v ξ ≤ (1 + 32 * ℓ * D) * α ∧
      ℓ * ε / 4 ≤ R ∧ R ≤ (32 * ℓ + 1 / D) * ε ∧ κ / 2 ≤ κ - 1 / R := by
  have hD : 0 < D := (div_pos (by norm_num : (0 : ℝ) < 8) hℓ).trans_le hDlarge
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  filter_upwards [hpos, eventually_exists_odd_radial_scale_exponent hℓ,
    eventually_radial_entry_bounds hℓ hDlarge] with ε hε hp hentry
  obtain ⟨p, hodd, hp, _, hα, hαhalf, _, _, hprod, hlog⟩ := hp
  let α : ℝ := 2 / ((p : ℝ) - 1)
  have hα₁ : α < 1 := hαhalf.trans (by norm_num)
  obtain ⟨v, hv, hvodd, hv₀, hvderiv₀, hvrange, hvode⟩ :=
    exists_smooth_odd_radial_trajectory (α := α) hα hα₁
  have hode (x : ℝ) (hx : 0 < x) :
      0 < v x ∧ v x < 1 - α ∧ HasDerivAt v (radialField α x (v x)) x :=
    ⟨(hvrange x hx).1, (hvrange x hx).2, hvode x hx.ne'⟩
  obtain ⟨hξ, hratio⟩ := hentry α hα hαhalf hlog
  let ξ := radialEntryXi α ℓ D ε
  have hξpos : 0 < ξ := zero_lt_one.trans_le hξ
  have hcomp := (radial_solution_estimates (s := 1) hα hα₁ zero_lt_one hv.contDiffOn
    hvderiv₀ hode ξ hξpos).2.2.2
  exact ⟨p, v, hodd, hp, hα, hαhalf, hprod, hv, hvodd, hv₀, hvderiv₀, hode, hξ,
    exp_neg_two_mul_radialEntryXi hα hℓ hD hε, hratio (v ξ) hcomp.1 hcomp.2⟩

end NLW

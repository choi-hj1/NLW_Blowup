module

public import NLW.Radial.AlongSlope
public import NLW.Radial.Comparison
public import NLW.Radial.CutScale

import NLW.Radial.Absorb
import NLW.Radial.EntryGap
import NLW.Radial.EndpointError
import NLW.Radial.SmallError
import Mathlib.Tactic.Ring

/-! # Uniform radial expansion

The entry and endpoint scales make the exponential and coefficient errors
smaller than the retained expansion remainder, uniformly over the stated
interval of scaled coordinates.
-/

public section

open Filter Set
open scoped Topology

namespace NLW

/-- The radius corresponding to a positive scaled coordinate. -/
noncomputable def radialXi (α L κ : ℝ) : ℝ :=
  Real.log (1 / (α * L * κ)) / 2

/-- The logarithmic radius has the prescribed scaled coordinate. -/
theorem radialKappa_radialXi {α L κ : ℝ} (hα : 0 < α) (hL : 0 < L) (hκ : 0 < κ) :
    radialKappa α L (radialXi α L κ) = κ := by
  have hden := mul_pos hα hL
  have hprod := mul_pos hden hκ
  rw [radialKappa, radialXi, show
    -2 * (Real.log (1 / (α * L * κ)) / 2) = -Real.log (1 / (α * L * κ)) by ring,
    Real.log_div one_ne_zero hprod.ne', Real.log_one, zero_sub, neg_neg,
    Real.exp_log hprod, mul_div_cancel_left₀ _ hden.ne']

/-- The radial expansion is uniform over the rounded scales, admissible slopes,
and scaled coordinates between a fixed positive lower bound and the cutoff. -/
theorem eventually_radial_expansion (n : ℕ) {ℓ D c : ℝ}
    (hℓ : 0 < ℓ) (hDlarge : 8 / ℓ ≤ D) (hc : 0 < c) :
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
            0 < ξ ∧ 1 < κ * R ∧ κ * R ≤ 1 + 32 * ℓ * D ∧ 0 < R ∧
              |κ - radialExpansion (2 * L) n R| ≤
                (1 + ((n + 1).factorial : ℝ) * 2 ^ (2 * n + 3)) *
                  L ^ (n + 1) / R ^ (n + 2) := by
  let B := 1 + 32 * ℓ * D
  let A := 32 * ℓ + 1 / D
  let m := 2 * n + 3
  have hD : 0 < D := (div_pos (by norm_num) hℓ).trans_le hDlarge
  have hB : 0 < B := add_pos zero_lt_one (mul_pos (mul_pos (by norm_num) hℓ) hD)
  have hA : 0 < A := add_pos (mul_pos (by norm_num) hℓ) (div_pos zero_lt_one hD)
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  filter_upwards [hpos, eventually_radial_entry_bounds hℓ hDlarge,
    eventually_mul_radial_entry_kappa_le_one hℓ hD, eventually_eight_mul_radialCut_lt_div hD,
    eventually_radial_entry_gap hA hD, eventually_rounded_radial_small_error_le hB hℓ m,
    eventually_radial_endpoint_error_le_pow n m hℓ hD,
    eventually_radial_error_absorb n hℓ (div_pos hB hc)] with
    ε hε hentry hscaleEntry hcut hgap hsmall htail habsorb
  intro L α hα hαhalf hround hlog v hv hcompare k hk
  let a := radialEntryXi α ℓ D ε
  let b := radialXi α L k
  let r := radialRatio α L v
  let κ := radialKappa α L
  have hL : 0 < L := mul_pos (pow_pos hε _) hℓ
  obtain ⟨hentryRadius, hentryAt⟩ := hentry α hα hαhalf hlog
  have ha : 0 < a := zero_lt_one.trans_le hentryRadius
  obtain ⟨_, hdeficit, _, hRa, _⟩ :=
    hentryAt (v a) (hcompare a ha).1 (hcompare a ha).2
  have hκa : κ a = D / ε := radial_kappa_radial_entry_xi hα hℓ hD hε
  have hκb : κ b = k := radialKappa_radialXi hα hL (hc.trans_le hk.1)
  have hkble : κ b ≤ 8 * radialCut ε := by rw [hκb]; exact hk.2
  have hab : a < b := by
    apply lt_of_not_ge
    intro hba
    have hκle : κ a ≤ κ b := antitone_radial_kappa hα hL hba
    rw [hκa] at hκle
    exact (hκle.trans hkble).not_gt hcut
  have hb : 0 < b := ha.trans hab
  obtain ⟨hvDiff, hvPos, hvUpper, _, hvEq⟩ := hv b hb
  obtain ⟨_, _, _, _, _, _, _, hprod⟩ :=
    radial_scaled_clock hα hL hb hvDiff hvPos hvUpper hvEq
  have hRa' : r a ≤ A * ε := by
    change (1 - v a) / (α * κ a) ≤ A * ε
    rwa [hκa]
  obtain ⟨_, hRmin, hhalf⟩ := hgap α L hα hL a b v hκa hRa' hkble hprod
  obtain ⟨hforcing, hαB, hαweak⟩ := hsmall α hα hround
  have hscale : L * κ a ≤ 1 := by rw [hκa]; exact hscaleEntry
  obtain ⟨hprodLo, hprodHi, hr, hfinite⟩ :=
    abs_radial_kappa_sub_expansion_le_along_slope n hα hL ha hab hB hv hdeficit
      hscale hαweak hαB hhalf
  have hRmax : r b ≤ B / c := by
    apply (le_div_iff₀ hc).mpr
    calc
      r b * c = c * r b := mul_comm _ _
      _ ≤ k * r b := mul_le_mul_of_nonneg_right hk.1 hr.le
      _ ≤ B := by rw [← hκb]; exact hprodHi
  have htail_b :
      (κ a + |radialExpansion (2 * L) n (r b / 2)|) * Real.exp (-r b / (4 * L)) ≤
        ε ^ m := by
    rw [hκa]
    exact htail (r b) hRmin
  have hfinal :
      |κ b - radialExpansion (2 * L) n (r b)| ≤
        (1 + ((n + 1).factorial : ℝ) * 2 ^ (2 * n + 3)) * L ^ (n + 1) / (r b) ^ (n + 2) := by
    calc
      _ ≤ ε ^ m + (ε ^ m + ((n + 1).factorial : ℝ) * (2 * L) ^ (n + 1) /
          (r b / 2) ^ (n + 2)) :=
        hfinite.trans (add_le_add htail_b (add_le_add hforcing le_rfl))
      _ = 2 * ε ^ (2 * n + 3) + ((n + 1).factorial : ℝ) * (2 * L) ^ (n + 1) /
          (r b / 2) ^ (n + 2) := by dsimp only [m]; ring
      _ ≤ _ := habsorb (r b) hr hRmax
  change 0 < b ∧ 1 < k * r b ∧ k * r b ≤ B ∧ 0 < r b ∧
    |k - radialExpansion (2 * L) n (r b)| ≤
      (1 + ((n + 1).factorial : ℝ) * 2 ^ (2 * n + 3)) * L ^ (n + 1) / (r b) ^ (n + 2)
  rw [← hκb]
  exact ⟨hb, hprodLo, hprodHi, hr, hfinal⟩

end NLW

module

public import NLW.Radial.Principal
public import NLW.Radial.Deficit

import NLW.Radial.JetBox
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Interior radial coefficient and integrated deficit bounds -/

public section

open Filter Set
open scoped ContDiff Interval Topology

namespace NLW

/-- The principal radial coefficient decreases with the nonnegative slope. -/
theorem radial_coefficient_antitone {α u v : ℝ} (hα : 0 ≤ α)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < 1) :
    (1 - (1 + 2 * α) * v ^ 2) / (1 - v ^ 2) ≤
      (1 - (1 + 2 * α) * u ^ 2) / (1 - u ^ 2) := by
  have huv₂ := pow_le_pow_left₀ hu huv 2
  have hv₂ : v ^ 2 < 1 := by
    simpa only [one_pow] using pow_lt_pow_left₀ hv (hu.trans huv) (by decide : 2 ≠ 0)
  have hrewrite {z : ℝ} (hz : z ^ 2 < 1) :
      (1 - (1 + 2 * α) * z ^ 2) / (1 - z ^ 2) = 1 - 2 * α * (z ^ 2 / (1 - z ^ 2)) := by
    have hn : 1 - (1 + 2 * α) * z ^ 2 = (1 - z ^ 2) - 2 * α * z ^ 2 := by ring
    rw [hn, sub_div, div_self (sub_pos.mpr hz).ne', mul_div_assoc]
  rw [hrewrite hv₂, hrewrite (huv₂.trans_lt hv₂)]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (div_le_div₀ (sq_nonneg v) huv₂ (sub_pos.mpr hv₂) (sub_le_sub_left huv₂ _))
    (mul_nonneg zero_le_two hα)) _

private theorem radialXi_exp_neg_two_mul {α L K : ℝ}
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) :
    radialXi α L (Real.exp (-2) * K) = radialXi α L K + 1 := by
  have hcoord : radialKappa α L (radialXi α L K + 1) = Real.exp (-2) * K := by
    calc
      _ = Real.exp (-2) * radialKappa α L (radialXi α L K) := by
        simp only [radialKappa, mul_add, mul_one, Real.exp_add, mul_div_right_comm]
        ring
      _ = _ := by rw [radialKappa_radialXi hα hL hK]
  rw [← hcoord, radialXi_radialKappa hα hL]

/-- From the axis through one unit beyond the cutoff radius, the principal
radial coefficient is bounded below by `exp (-2) * L * K`. -/
theorem eventually_radial_interior_coefficient {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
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
          0 < ξc ∧ ∀ ξ ∈ Icc 0 (ξc + 1),
            Real.exp (-2) * L * K ≤ (1 - (1 + 2 * α) * (v ξ) ^ 2) / (1 - (v ξ) ^ 2) := by
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hc : 0 < Real.exp (-2) := Real.exp_pos _
  have hc₁ : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  filter_upwards [hpos, tendsto_radialCut_atTop.eventually_ge_atTop 1,
    eventually_radial_principal hℓ hc] with ε hε hK₁ hprincipal
  intro L K α hα hαhalf hround hlog v hv0 hvs hv hcompare ξc
  let k := Real.exp (-2) * K
  let R := radialRatio α L v (ξc + 1)
  have hL : 0 < L := mul_pos (pow_pos hε _) hℓ
  have hK : 0 < K := radialCut_pos hε
  have hk : 0 < k := mul_pos hc hK
  have hKmem : K ∈ Icc (Real.exp (-2)) (8 * K) :=
    ⟨hc₁.trans hK₁, le_mul_of_one_le_left hK.le (by norm_num)⟩
  have hkmem : k ∈ Icc (Real.exp (-2)) (8 * K) :=
    ⟨le_mul_of_one_le_right hc.le hK₁,
      (mul_le_of_le_one_left hK.le hc₁).trans hKmem.2⟩
  have hξc : 0 < ξc := (hprincipal α hα hαhalf hround hlog v hv hcompare K hKmem).1
  have hshift : radialXi α L k = ξc + 1 := radialXi_exp_neg_two_mul hα hL hK
  have hright : 0 < ξc + 1 := add_pos hξc zero_lt_one
  have hvm := hv (ξc + 1) hright
  have hprincipal' := hprincipal α hα hαhalf hround hlog v hv hcompare k hkmem
  dsimp only at hprincipal'
  rw [hshift] at hprincipal'
  have hR : 0 < R := hprincipal'.2.2.2.1
  have hP : L * k ^ 2 ≤ radialP α k R := hprincipal'.2.2.2.2.2.2.1
  have hkR : α * k * R = 1 - v (ξc + 1) := by
    have hk' : radialKappa α L (ξc + 1) = k := by
      rw [← hshift, radialKappa_radialXi hα hL hk]
    change α * k * ((1 - v (ξc + 1)) / (α * radialKappa α L (ξc + 1))) = _
    rw [hk', mul_div_cancel₀ _ (mul_pos hα hk).ne']
  rw [radialP_eq_mul_coefficient hα hk hR
    (hkR.symm ▸ sub_lt_self 1 hvm.2.1) (by rw [hkR, sub_sub_cancel])] at hP
  have hend : Real.exp (-2) * L * K ≤
      (1 - (1 + 2 * α) * (v (ξc + 1)) ^ 2) / (1 - (v (ξc + 1)) ^ 2) := by
    apply (mul_le_mul_iff_of_pos_left hk).mp
    calc
      k * (Real.exp (-2) * L * K) = L * k ^ 2 := by dsimp [k]; ring
      _ ≤ _ := hP
  have hmono : StrictMonoOn v (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) hvs.continuous.continuousOn
    intro s hs
    rw [interior_Ici] at hs
    exact (hv s hs).2.2.2.1
  refine ⟨hξc, ?_⟩
  intro ξ hξ
  have hvnonneg : 0 ≤ v ξ := by
    rw [← hv0]
    exact hmono.monotoneOn le_rfl hξ.1 hξ.1
  exact hend.trans (radial_coefficient_antitone hα.le hvnonneg
    (hmono.monotoneOn hξ.1 hright.le hξ.2) (hvm.2.2.1.trans (sub_lt_self 1 hα)))

/-- The cutoff radius multiplied by the rounded parameter is at most `ε`
for sufficiently small positive `ε`. -/
theorem eventually_radial_cut_radius_mul_le {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let L := ε ^ 2 * ℓ
      ∀ α : ℝ, 0 < α → α < 1 / 2 →
        |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
        |Real.log (1 / (α * L)) - 1 / ε| ≤ α →
        α * radialXi α L (radialCut ε) ≤ ε := by
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hlt : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1 := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [hpos, hlt, tendsto_radialCut_atTop.eventually_ge_atTop 1,
    eventually_rounded_radial_scale_le_pow hℓ 2] with ε hε hεlt hK₁ hαsmall
  intro L α hα hαhalf hround hlog
  let K := radialCut ε
  let ξc := radialXi α L K
  have hL : 0 < L := mul_pos (pow_pos hε _) hℓ
  have hK : 0 < K := radialCut_pos hε
  have hαL := mul_pos hα hL
  have hExp : Real.exp (-2 * ξc) = α * L * K := by
    rw [← mul_radial_kappa_eq_exp hα.ne' hL.ne', radialKappa_radialXi hα hL hK]
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK₁
  have hEq := Real.log_exp (-2 * ξc)
  rw [hExp, Real.log_mul hαL.ne' hK.ne'] at hEq
  have hUpper := (abs_le.mp hlog).2
  rw [Real.log_div one_ne_zero hαL.ne', Real.log_one, zero_sub] at hUpper
  have hInv : 1 ≤ 1 / ε := (le_div_iff₀ hε).mpr (by simpa only [one_mul] using hεlt.le)
  have hξc : ξc ≤ 1 / ε := by linarith only [hEq, hlogK, hUpper, hαhalf, hInv]
  calc
    α * ξc ≤ α * (1 / ε) := mul_le_mul_of_nonneg_left hξc hα.le
    _ ≤ ε ^ 2 * (1 / ε) :=
      mul_le_mul_of_nonneg_right (hαsmall α hα hround) (by positivity)
    _ = ε := by field_simp [hε.ne']

/-- Whenever the rounded parameter times the cutoff radius is at most one,
the integrated slope deficit up to that radius is at most seventeen. -/
theorem integral_radial_deficit_to_cut_le {α L ε : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (hv : ContinuousOn v (Ici 0))
    (hcompare : ∀ t > 0, (1 - α) * radialReference t ≤ v t)
    (hξ : 0 ≤ radialXi α L (radialCut ε)) (hscale : α * radialXi α L (radialCut ε) ≤ 1) :
    (∫ t in (0 : ℝ)..radialXi α L (radialCut ε), 1 - v t) ≤ 17 := by
  linarith only [integral_radial_deficit_le hα hξ hv hcompare, hscale]

end NLW

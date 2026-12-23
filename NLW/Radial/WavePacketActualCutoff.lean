module

public import NLW.Radial.WavePacketActualChart
public import NLW.Radial.JoinedIncidentTaper

import all NLW.Radial.JoinedIncidentTaper
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The tapers and the cutoffs of the charts

Lemma 6.2 and step 4 of the proof of Lemma 5.5. The taper of a chart is `χ(κ) χ_K(κ)` times a
function of `|z| / d` with support in `|z| ≤ 4 d`. The cutoff of a chart is meant to be one on the
support of the taper, which holds when `ε^(1/8) ≤ 1/2` (under the hypotheses of
`wavePacketChartCutoff_eq_one`), and is supported over `|z| ≤ 5 d` and `3/8 ≤ κ ≤ 5 K / 8` (under
the hypotheses of `tsupport_wavePacketChartCutoff`). Both are functions of affine radial arguments
with slopes of size at most `8 ε^(7/8)` and of `z / d`. For `0 < ε ≤ 1`, `1 ≤ K` and `1 / d ≤ η =
ε^(7/8)` their derivatives of order `n` are at most a constant times `η ^ n`; this file states that
bound for the taper.
-/

public section

open Set
open scoped ContDiff

namespace NLW

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The product of two ramps in the radial coordinate and a function of the scaled angular
coordinates. -/
private noncomputable def ramps (H : Plane → ℝ) (a b a' b' d : ℝ) (y : Space) : ℝ :=
  Real.smoothTransition (a * y 0 + b) * Real.smoothTransition (a' * y 0 + b') *
    H (d⁻¹ • wavePacketAngular y)

private theorem contDiff_coord : ContDiff ℝ ∞ fun y : Space => y 0 := by
  have h : (fun y : Space => y 0) = joinedIncidentCoordCLM 0 :=
    funext fun y => (joinedIncidentCoordCLM_apply 0 y).symm
  rw [h]
  exact (joinedIncidentCoordCLM 0).contDiff

private theorem contDiff_ramp (a b : ℝ) :
    ContDiff ℝ ∞ fun y : Space => Real.smoothTransition (a * y 0 + b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_coord).add contDiff_const)

private theorem contDiff_scaled {H : Plane → ℝ} (hH : ContDiff ℝ ∞ H) (d : ℝ) :
    ContDiff ℝ ∞ fun y : Space => H (d⁻¹ • wavePacketAngular y) :=
  hH.comp ((d⁻¹ • wavePacketAngular : Space →L[ℝ] Plane).contDiff)

private theorem contDiff_ramps {H : Plane → ℝ} (hH : ContDiff ℝ ∞ H) (a b a' b' d : ℝ) :
    ContDiff ℝ ∞ (ramps H a b a' b' d) :=
  ((contDiff_ramp a b).mul (contDiff_ramp a' b')).mul (contDiff_scaled hH d)

private theorem ramp_jets (m : ℕ) : ∃ C ≥ (0 : ℝ), ∀ {a b η : ℝ}, |a| ≤ 8 * η → ∀ n ≤ m,
    ∀ y : Space, ‖iteratedFDeriv ℝ n (fun y : Space => Real.smoothTransition (a * y 0 + b)) y‖ ≤
      C * (8 * η) ^ n := by
  obtain ⟨C, hC, h⟩ := exists_bound_iteratedFDeriv_smoothTransition m
  refine ⟨C, hC, fun {a b η} ha n hn y => ?_⟩
  have h₁ : (fun y : Space => Real.smoothTransition (a * y 0 + b)) =
      Real.smoothTransition ∘ joinedIncidentAffine (a • joinedIncidentCoordCLM 0) b := by
    funext x
    simp only [Function.comp_apply, joinedIncidentAffine_apply, smul_apply, smul_eq_mul,
      joinedIncidentCoordCLM_apply]
  rw [h₁]
  refine norm_iteratedFDeriv_comp_affine_le Real.smoothTransition.contDiff _ hC ?_ n (h n hn) y
  rw [joinedIncidentAffine_contLinear, norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (norm_joinedIncidentCoordCLM_le 0)).trans ha

private theorem scaled_jets {H : Plane → ℝ} (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H)
    (m : ℕ) : ∃ C ≥ (0 : ℝ), ∀ {d η : ℝ}, 0 < d → d⁻¹ ≤ 8 * η → ∀ n ≤ m, ∀ y : Space,
      ‖iteratedFDeriv ℝ n (fun y : Space => H (d⁻¹ • wavePacketAngular y)) y‖ ≤
        C * (8 * η) ^ n := by
  obtain ⟨C, hC, h⟩ := HasCompactSupport.exists_bound_iteratedFDeriv hHc hH m
  refine ⟨C, hC, fun {d η} hd hdη n hn y => ?_⟩
  let P : Space →L[ℝ] Plane := d⁻¹ • wavePacketAngular
  have hP : ‖P‖ ≤ 8 * η := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hd.le)]
    exact (mul_le_of_le_one_right (inv_nonneg.2 hd.le) norm_wavePacketAngular_le).trans hdη
  change ‖iteratedFDeriv ℝ n (H ∘ P) y‖ ≤ _
  rw [P.iteratedFDeriv_comp_right hH y (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul (h n hn _) (pow_le_pow_left₀ (norm_nonneg _) hP n)
    (pow_nonneg (norm_nonneg _) n) hC

/-- The derivatives of a product of ramps have the scale of its arguments. -/
private theorem ramps_jets {H : Plane → ℝ} (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H)
    (m : ℕ) : ∃ A ≥ (0 : ℝ), ∀ {a b a' b' d η : ℝ}, 0 ≤ η → |a| ≤ 8 * η → |a'| ≤ 8 * η → 0 < d →
      d⁻¹ ≤ 8 * η → ∀ n ≤ m, ∀ y : Space,
        ‖iteratedFDeriv ℝ n (fun y => (ramps H a b a' b' d y : ℂ)) y‖ ≤ A * η ^ n := by
  obtain ⟨C, hC, h₁⟩ := ramp_jets m
  obtain ⟨B, hB, h₂⟩ := scaled_jets hH hHc m
  have hA : 0 ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ m * (C * C) * B) := by positivity
  refine ⟨(2 : ℝ) ^ m * ((2 : ℝ) ^ m * (C * C) * B) * 8 ^ m, by positivity, ?_⟩
  intro a b a' b' d η hη ha ha' hd hdη n hn y
  have h8 : 0 ≤ 8 * η := by positivity
  refine (norm_iteratedFDeriv_ofReal_le (contDiff_ramps hH a b a' b' d) n y).trans ?_
  refine (norm_iteratedFDeriv_mul_scaled ((contDiff_ramp a b).mul (contDiff_ramp a' b'))
    (contDiff_scaled hH d) (by positivity) hB h8 hn (fun j hj x =>
      norm_iteratedFDeriv_mul_scaled (contDiff_ramp a b) (contDiff_ramp a' b') hC hC h8 hj
        (fun i hi x => h₁ ha i hi x) (fun i hi x => h₁ ha' i hi x) x)
    (fun j hj x => h₂ hd hdη j hj x) y).trans ?_
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) hn) hA) (pow_nonneg hη n)

private theorem abs_ramps_le {H : Plane → ℝ} (hH : ∀ ζ, H ζ ∈ Icc (0 : ℝ) 1) (a b a' b' d : ℝ)
    (y : Space) : |ramps H a b a' b' d y| ≤ 1 := by
  have h₁ := Real.smoothTransition.nonneg (a * y 0 + b)
  have h₂ := Real.smoothTransition.nonneg (a' * y 0 + b')
  have h₃ := (hH (d⁻¹ • wavePacketAngular y)).1
  rw [ramps, abs_of_nonneg (mul_nonneg (mul_nonneg h₁ h₂) h₃)]
  have h₄ := mul_le_mul (Real.smoothTransition.le_one (a * y 0 + b))
    (Real.smoothTransition.le_one (a' * y 0 + b')) h₂ zero_le_one
  exact (mul_le_mul h₄ (hH _).2 h₃ (by norm_num)).trans_eq (by norm_num)

private noncomputable def bump (r : ℝ) (hr : 0 < r) : ContDiffBump (0 : Plane) :=
  ⟨r, r + 1, hr, lt_add_one r⟩

private theorem bump_mem (r : ℝ) (hr : 0 < r) (ζ : Plane) : bump r hr ζ ∈ Icc (0 : ℝ) 1 :=
  ⟨(bump r hr).nonneg, (bump r hr).le_one⟩

/-- The taper of a chart in Lemma 6.2: `χ(κ) χ_K(κ)` with `κ = 1 + ε x`, times a function which is
one for `|z| ≤ 3 d` and vanishes for `|z| ≥ 4 d`. -/
noncomputable def wavePacketTaper (ε K d : ℝ) (y : Space) : ℝ :=
  joinedIncidentRadialEnvelope ε K (y 0) * bump 3 (by norm_num) (d⁻¹ • wavePacketAngular y)

/-- The cutoff of a chart: one for `|z| ≤ 4 d` and `1/2 ≤ κ ≤ K / 2`, and zero unless
`|z| ≤ 5 d` and `3/8 ≤ κ ≤ 5 K / 8`. -/
noncomputable def wavePacketChartCutoff (ε K d : ℝ) (y : Space) : ℝ :=
  ramps (bump 4 (by norm_num)) (8 * ε) 5 (-(8 * ε / K)) (5 - 8 / K) d y

private theorem taper_eq {ε : ℝ} (hε : 0 < ε) (K d : ℝ) :
    wavePacketTaper ε K d = ramps (bump 3 (by norm_num)) (2 * ε ^ (7 / 8 : ℝ)) 2
      (-(4 * ε / K)) (2 - 4 / K) d := by
  have h₀ : 0 < ε ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hε _
  funext y
  have h₁ : (1 + ε * y 0 - (1 - ε ^ (1 / 8 : ℝ))) / (ε ^ (1 / 8 : ℝ) / 2) =
      2 * ε ^ (7 / 8 : ℝ) * y 0 + 2 := by
    have h₂ : ε = ε ^ (7 / 8 : ℝ) * ε ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_add hε]
      norm_num
    rw [div_eq_iff (by positivity)]
    linear_combination y 0 * h₂
  have h₂ : 2 - 4 * ((1 + ε * y 0) / K) = -(4 * ε / K) * y 0 + (2 - 4 / K) := by ring
  simp only [wavePacketTaper, ramps, joinedIncidentRadialEnvelope, joinedIncidentLeftTransition,
    inwardRadialCutoff, h₁, h₂]

theorem contDiff_wavePacketTaper {ε : ℝ} (hε : 0 < ε) (K d : ℝ) :
    ContDiff ℝ ∞ (wavePacketTaper ε K d) := by
  rw [taper_eq hε]
  exact contDiff_ramps (bump 3 _).contDiff _ _ _ _ _

theorem abs_wavePacketTaper_le {ε : ℝ} (hε : 0 < ε) (K d : ℝ) (y : Space) :
    |wavePacketTaper ε K d y| ≤ 1 := by
  rw [taper_eq hε]
  exact abs_ramps_le (bump_mem 3 _) _ _ _ _ _ _

/-- Lemma 6.2 and (5.6): for `0 < ε ≤ 1`, `1 ≤ K`, `0 < d` and `1 / d ≤ η = ε ^ (7/8)`, the
derivatives of the taper of order `n ≤ m` are at most `A * η ^ n`, with `A` depending on `m` only.
The scale comes from the left radial cutoff and from the angular restriction `1 / d ≤ η`; at fixed
`d` the angular derivatives need not be small as `ε → 0`. -/
theorem exists_wavePacketTaper_jets (m : ℕ) : ∃ A ≥ (0 : ℝ), ∀ {ε K d : ℝ}, ε ∈ Ioc (0 : ℝ) 1 →
    1 ≤ K → 0 < d → d⁻¹ ≤ ε ^ (7 / 8 : ℝ) → ∀ n ≤ m, ∀ y : Space,
      ‖iteratedFDeriv ℝ n (fun y => (wavePacketTaper ε K d y : ℂ)) y‖ ≤
        A * (ε ^ (7 / 8 : ℝ)) ^ n := by
  obtain ⟨A, hA, h⟩ := ramps_jets (bump 3 (by norm_num)).contDiff
    (bump 3 (by norm_num)).hasCompactSupport m
  refine ⟨A, hA, fun {ε K d} hε hK hd hdη n hn y => ?_⟩
  have hη : 0 ≤ ε ^ (7 / 8 : ℝ) := Real.rpow_nonneg hε.1.le _
  have hle : ε ≤ ε ^ (7 / 8 : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2 (by norm_num : (7 / 8 : ℝ) ≤ 1)
  have h₁ : 0 ≤ 4 * ε := by linarith only [hε.1]
  have h₂ : |-(4 * ε / K)| ≤ 8 * ε ^ (7 / 8 : ℝ) := by
    rw [abs_neg, abs_of_nonneg (div_nonneg h₁ (zero_le_one.trans hK))]
    exact (div_le_self h₁ hK).trans (by linarith only [hle, hη])
  rw [taper_eq hε.1]
  exact h hη (by rw [abs_of_nonneg (by positivity)]; linarith only [hη]) h₂ hd
    (hdη.trans (by linarith only [hη])) n hn y

end NLW

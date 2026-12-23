module

public import NLW.Angular.DyadicEnergy

import NLW.Angular.DyadicFinite
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Infinite weighted dyadic block estimates -/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "𝓕₂" => Lp.fourierTransformₗᵢ Space ℂ
local notation "P" => dyadicFourierProjection

/-- The sharp dyadic Fourier projections sum unconditionally to the input in L². -/
theorem hasSum_dyadicFourierProjection (U : L²) : HasSum (fun m => P m U) U := by
  refine hasSum_starProjection_l2FourierBand measurableSet_dyadicShell
    pairwise_disjoint_dyadicShell ?_ U
  exact Filter.Eventually.of_forall fun ξ => by
    rw [iUnion_dyadicShell]
    exact Set.mem_univ ξ

private theorem dyadicProjectionEnergyTerm_eq_weighted_norm_sq
    (s : ℤ) (U : L²) (m : ℕ) :
    dyadicProjectionEnergyTerm s U m =
      ((2 : ℝ) ^ ((m : ℤ) * s) * ‖P m U‖) ^ 2 := by
  rw [dyadicProjectionEnergyTerm, mul_pow, mul_comm (2 : ℤ) s, zpow_mul,
    ← Real.rpow_intCast (2 : ℝ) ((m : ℤ) * s), Int.cast_mul,
    Int.cast_natCast, Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_intCast]
  change (((2 : ℝ) ^ m) ^ s) ^ ((2 : ℕ) : ℤ) * ‖P m U‖ ^ 2 = _
  rw [zpow_natCast]

/-- Near and far dyadic block estimates bound the full discrete Sobolev energy
at order `u - d + 1`. The inequality is in the extended nonnegative reals. -/
theorem dyadic_commutator_dyadicSobolevEnergy_le
    (T : L² →L[ℂ] L²) (U : L²) {u d : ℤ} {C : ℝ}
    (hu : |u| ≤ 5) (hd : d = -2 ∨ d = 0) (hC : 0 ≤ C)
    (hnear : ∀ (m l : ℕ) (V : L²), m ≤ l + 1 ∧ l ≤ m + 1 →
      ‖P m (T (P l V))‖ ≤ C * (2 : ℝ) ^ ((m : ℝ) * ((d : ℝ) - 1)) * ‖P l V‖)
    (hfar : ∀ (m l : ℕ) (V : L²), l + 2 ≤ m ∨ m + 2 ≤ l →
      ‖P m (T (P l V))‖ ≤ C * (2 : ℝ) ^ (-(10 * (↑(max m l) : ℤ))) * ‖P l V‖) :
    dyadicSobolevEnergy (u - d + 1) (𝓕₂ (T U) : Space → ℂ) ≤
      ENNReal.ofReal (((292 / 3 : ℝ) * C) ^ 2) *
        dyadicSobolevEnergy u (𝓕₂ U : Space → ℂ) := by
  let s := u - d + 1
  let K : ℝ := (292 / 3 : ℝ) * C
  have hd₁ : (-2 : ℝ) ≤ (d : ℝ) := by rcases hd with rfl | rfl <;> norm_num
  have hd₂ : (d : ℝ) ≤ 0 := by rcases hd with rfl | rfl <;> norm_num
  have hinput : Tendsto (fun I : Finset ℕ => ∑ l ∈ I, P l U) atTop (𝓝 U) := by
    simpa only [HasSum, SummationFilter.unconditional_filter] using
      hasSum_dyadicFourierProjection U
  have hT := (T.continuous.tendsto U).comp hinput
  rw [dyadicSobolevEnergy_fourierTransform_eq_iSup s (T U)]
  refine iSup_le fun N => ?_
  have hcontin : Continuous (fun V : L² =>
      ∑ m ∈ Finset.range N, dyadicProjectionEnergyTerm s V m) := by
    refine continuous_finsetSum _ fun m _ => ?_
    unfold dyadicProjectionEnergyTerm
    exact continuous_const.mul (((P m).continuous.norm).pow 2)
  have hlimit := ENNReal.tendsto_ofReal ((hcontin.tendsto (T U)).comp hT)
  refine le_of_tendsto' hlimit fun I => ?_
  have hcast (m : ℕ) :
      (2 : ℝ) ^ ((m : ℝ) * ((u : ℝ) - (d : ℝ) + 1)) = (2 : ℝ) ^ ((m : ℤ) * s) := by
    rw [← Real.rpow_intCast]
    simp only [s, Int.cast_mul, Int.cast_natCast, Int.cast_add, Int.cast_sub, Int.cast_one]
  have hfinite := dyadic_commutator_finite_l2_le (Finset.range N) I
    (fun l => P l U) (fun m l => P m (T (P l U)))
    (abs_le.mp hu).1 (abs_le.mp hu).2 hd₁ hd₂ hC
    (fun m _ l _ => hnear m l U) (fun m _ l _ => hfar m l U)
  simp_rw [hcast, ← map_sum (P _), ← map_sum T,
    ← dyadicProjectionEnergyTerm_eq_weighted_norm_sq] at hfinite
  change _ ≤ K * _ at hfinite
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hfinite 2
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun m _ =>
    dyadicProjectionEnergyTerm_nonneg _ _ m), Real.sq_sqrt (Finset.sum_nonneg fun l _ =>
    dyadicProjectionEnergyTerm_nonneg _ _ l)] at hsq
  change ENNReal.ofReal (∑ m ∈ Finset.range N,
    dyadicProjectionEnergyTerm s (T (∑ l ∈ I, P l U)) m) ≤
      ENNReal.ofReal (K ^ 2) * dyadicSobolevEnergy u (𝓕₂ U : Space → ℂ)
  calc
    _ ≤ ENNReal.ofReal (K ^ 2 * ∑ l ∈ I, dyadicProjectionEnergyTerm u U l) :=
      ENNReal.ofReal_le_ofReal hsq
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul (sq_nonneg K), dyadicSobolevEnergy_fourierTransform_eq_tsum,
        ENNReal.ofReal_sum_of_nonneg (fun l _ => dyadicProjectionEnergyTerm_nonneg u U l)]
      exact mul_le_mul_right (sum_le_tsum _) _

/-- The two dyadic block estimates bound the weighted Fourier integral at order
`u - d + 1` by the input integral at order `u`. A finite input energy therefore
gives finite output energy, with a constant independent of the input and truncations. -/
theorem dyadic_commutator_fourierSobolevEnergy_le
    (T : L² →L[ℂ] L²) (U : L²) {u d : ℤ} {C : ℝ}
    (hu : |u| ≤ 5) (hd : d = -2 ∨ d = 0) (hC : 0 ≤ C)
    (hnear : ∀ (m l : ℕ) (V : L²), m ≤ l + 1 ∧ l ≤ m + 1 →
      ‖P m (T (P l V))‖ ≤ C * (2 : ℝ) ^ ((m : ℝ) * ((d : ℝ) - 1)) * ‖P l V‖)
    (hfar : ∀ (m l : ℕ) (V : L²), l + 2 ≤ m ∨ m + 2 ≤ l →
      ‖P m (T (P l V))‖ ≤ C * (2 : ℝ) ^ (-(10 * (↑(max m l) : ℤ))) * ‖P l V‖) :
    fourierSobolevEnergy (u - d + 1) (𝓕₂ (T U) : Space → ℂ) ≤
      ENNReal.ofReal ((4 : ℝ) ^ (u.natAbs + (u - d + 1).natAbs) *
        (((292 / 3 : ℝ) * C) ^ 2)) * fourierSobolevEnergy u (𝓕₂ U : Space → ℂ) := by
  let s := u - d + 1
  have hout := (dyadicProjectionEnergy_comparable s (T U)).2
  have hin := (dyadicProjectionEnergy_comparable u U).1
  rw [← dyadicSobolevEnergy_fourierTransform_eq_tsum] at hout hin
  refine hout.trans ((mul_le_mul_right
    (dyadic_commutator_dyadicSobolevEnergy_le T U hu hd hC hnear hfar) _).trans ?_)
  refine (mul_le_mul_right (mul_le_mul_right hin _) _).trans_eq ?_
  rw [pow_add, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  dsimp only [s]
  ac_rfl

end NLW

module

public import NLW.Acoustic.SeedStageLevel
public import NLW.Acoustic.OuterChartDataStageBounds
public import NLW.Acoustic.OuterChartDataHistoryInward
import all NLW.Acoustic.SeedStageClose
import NLW.Acoustic.SeedTaperSlowParts
import NLW.Acoustic.SeedTaperParts
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The heat trace and the rest of the potential for all lengths

Section 3.3, (3.26) and Section 4.3. The Laplacian in the slow position of the mean of the inward
potential at `κ = 1`, divided by `ε²`, has bounds which do not depend on the length of the history,
for small `ε`. The first slow coefficient is the same for all lengths, and the others carry half a
power of `ε`. The threshold for `ε` depends on the length.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

/-- Bounds on the slices give bounds of the restriction to `κ = 1` as a function of the chart
position and the angles. -/
theorem SeedTaperAtlas.SeedStageJetBound.outerChart_slice {ι K : Type*} {S : SeedTaperAtlas ι K}
    {F : K → Lift → ℝ} {B : ℕ → ℝ} (h : S.SeedStageJetBound B F) (hF : S.Good F) (hlo : ∀ k, S.lo k = -2) :
    OuterChartStageJetLE S (fun k ↦ outerChartSlab (S.disk k)) B fun k z ↦ F k ((0, z.1), z.2) := fun n ↦ by
  obtain ⟨ε₁, hε₁, hb⟩ := h n
  refine ⟨ε₁, hε₁, fun k hk z hz j hj ↦ ?_⟩
  let L : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] Lift :=
    ((0 : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))).prod
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
    rw [one_mul]
    refine max_le (max_le ?_ (norm_fst_le z)) (norm_snd_le z)
    change ‖(0 : ℝ)‖ ≤ _
    rw [norm_zero]
    exact norm_nonneg z
  have he (z : (ℝ × ℝ) × (ℝ × ℝ)) : L z + 0 = ((0, z.1), z.2) := add_zero _
  have hq : (((0, z.1), z.2) : Lift) ∈ S.dom k := by
    refine ⟨⟨?_, hz⟩, mem_univ _⟩
    rw [hlo]
    exact ⟨by norm_num, S.hi_pos⟩
  have h₁ := seedTaper_norm_iteratedFDeriv_comp_affine_le L hL 0 (f := F k) (x := z)
    (by rw [he]; exact hF.reg.contDiffAt hq) j
  simp only [he] at h₁
  exact h₁.trans (hb k hk _ hq j hj)

namespace SeedStageHistories

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} (E : SeedStageHistories hN hΛ aStar d)

private theorem slowPart_eq (r : ℕ) : (E.level r).slowPart 0 = E.toSeedTaperHistory.slowPart 0 := by
  funext k q
  exact congrArg (fun G : InwardSmoothBackground k.1.start ↦ G.value
    (1 + k.1.eps * q.1.1, (E.seedStageAtlas.point k q.1.2 : Space)))
      ((E.slow_zero_all k.1 r).trans (E.slow_zero_all k.1 0).symm)

/-- The slow coefficients of positive order without the factor `ε^(1/2)`. -/
private def slowHalf (r : ℕ) (k : E.toSeedTaperHistory.family.ChartIndex) (q : Lift) : ℝ :=
  ∑ m ∈ Finset.range r, k.1.eps ^ (((m + 1 : ℕ) : ℝ) - 1 / 2) * (E.level r).slowPart (m + 1) k q

private theorem slowHalf_class (r : ℕ) : SeedTaperClass E.seedStageAtlas.toSeedTaperWindow (E.slowHalf r) :=
  SeedTaperClass.sum _ fun m hm ↦
    ((E.level r).slowPart_good (m := m + 1) (by omega) (Finset.mem_range.mp hm)).1

private theorem slowSum_eq (r : ℕ) (k : E.toSeedTaperHistory.family.ChartIndex) (q : Lift) :
    (E.level r).slowSum k q = E.toSeedTaperHistory.slowPart 0 k q + k.1.eps ^ (1 / 2 : ℝ) * E.slowHalf r k q := by
  refine ((E.level r).outerChart_slowSum_eq k q).trans
    (congrArg₂ (· + ·) (congrFun (congrFun (E.slowPart_eq r) k) q) ?_)
  unfold SeedTaperHistory.outerChartSlowNext slowHalf
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← mul_assoc, ← Real.rpow_add k.1.eps_pos, add_sub_cancel, Real.rpow_natCast]
  rfl

private theorem heatTrace_eq (r : ℕ) (k : E.toSeedTaperHistory.family.ChartIndex) {y : ℝ × ℝ}
    (hy : y ∈ E.seedStageAtlas.disk k) : (E.level r).outerChartHeatTrace k y =
      E.toSeedTaperHistory.outerChartHeatTrace k y +
        k.1.eps ^ (1 / 2 : ℝ) * outerChartLap (E.slowHalf r) k ((0, y), 0) := by
  have hq : (((0, y), 0) : Lift) ∈ E.seedStageAtlas.dom k :=
    ⟨⟨⟨by change (-2 : ℝ) < 0; norm_num, by change (0 : ℝ) < 2; norm_num⟩, hy⟩, mem_univ _⟩
  have hp : SeedTaperReg E.seedStageAtlas.toSeedTaperWindow (E.toSeedTaperHistory.slowPart 0) :=
    E.toSeedTaperHistory.slowPart_reg le_rfl
  have key (s : ℕ) : (E.level s).outerChartHeatTrace k y = outerChartLap (E.toSeedTaperHistory.slowPart 0) k
      ((0, y), 0) + k.1.eps ^ (1 / 2 : ℝ) * outerChartLap (E.slowHalf s) k ((0, y), 0) := by
    have hh := (E.slowHalf_class s).reg
    have hc : SeedTaperReg E.seedStageAtlas.toSeedTaperWindow fun k q ↦
        k.1.eps ^ (1 / 2 : ℝ) * E.slowHalf s k q :=
      ⟨fun k ↦ contDiffOn_const.mul (hh.smooth k), fun k z hz t s ↦ congrArg (_ * ·) (hh.per₁ k z hz t s),
        fun k z hz s t ↦ congrArg (_ * ·) (hh.per₂ k z hz s t)⟩
    have h₁ : (E.level s).slowSum = fun k q ↦ E.toSeedTaperHistory.slowPart 0 k q +
        k.1.eps ^ (1 / 2 : ℝ) * E.slowHalf s k q := funext fun k ↦ funext fun q ↦ E.slowSum_eq s k q
    have h₀ : (E.level s).outerChartHeatTrace k y =
        outerChartLap (K := E.toSeedTaperHistory.family.ChartIndex) (E.level s).slowSum k ((0, y), 0) := rfl
    exact h₀.trans ((congrArg (fun F ↦ outerChartLap F k ((0, y), 0)) h₁).trans
      ((outerChartLap_add hp hc hq).trans (congrArg (outerChartLap (E.toSeedTaperHistory.slowPart 0) k
        ((0, y), 0) + ·) (outerChartLap_const_mul hh (fun k ↦ k.1.eps ^ (1 / 2 : ℝ)) hq))))
  have h₀ : E.toSeedTaperHistory.outerChartHeatTrace k y = _ := key 0
  have hz : E.slowHalf 0 = fun _ _ ↦ (0 : ℝ) := funext fun k ↦ funext fun q ↦ Finset.sum_range_zero _
  have hz' : outerChartLap (E.slowHalf 0) k ((0, y), 0) = 0 := by
    have h (e : Lift) : seedTaperDir e (fun (_ : E.toSeedTaperHistory.family.ChartIndex) (_ : Lift) ↦ (0 : ℝ)) =
        fun _ _ ↦ 0 := by
      funext k q
      change fderiv ℝ (fun _ : Lift ↦ (0 : ℝ)) q e = 0
      rw [fderiv_const_apply, zero_apply]
    rw [hz]
    unfold outerChartLap
    rw [h, h, h, h, add_zero]
  rw [hz', mul_zero, add_zero] at h₀
  exact (key r).trans (congrArg (· + _) h₀.symm)

/-- (3.26), one sequence of bounds for the histories of all lengths. -/
theorem exists_level_heat_bound : ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧ ∀ r, OuterChartStageJetLE E.seedStageAtlas
    E.seedStageAtlas.disk B (E.level r).outerChartHeatTrace := by
  choose hs C hC using E.toSeedTaperHistory.outerChart_heat.bounded
  refine ⟨fun n ↦ |C n| + 1, fun n ↦ by positivity, fun r n ↦ ?_⟩
  obtain ⟨hD, C', hC'⟩ := (E.slowHalf_class r).outerChart_lap.outerChart_plane two_pos
    (fun _ ↦ by change (-2 : ℝ) ≤ -1; norm_num) n
  obtain ⟨ε₁, hε₁, hsmall⟩ := SeedTaperAtlas.exists_small (abs_nonneg C')
  refine ⟨ε₁, hε₁, fun k hk y hy j hj ↦ ?_⟩
  have hopen := (E.seedStageAtlas.disk_open k).mem_nhds hy
  let G : ℝ × ℝ → ℝ := fun y ↦ outerChartLap (E.slowHalf r) k ((0, y), 0)
  have h₁ : (E.level r).outerChartHeatTrace k =ᶠ[𝓝 y] E.toSeedTaperHistory.outerChartHeatTrace k +
      k.1.eps ^ (1 / 2 : ℝ) • G := by
    filter_upwards [hopen] with x hx
    exact E.heatTrace_eq r k hx
  have h₀ : 0 ≤ k.1.eps ^ (1 / 2 : ℝ) := Real.rpow_nonneg k.1.eps_pos.le _
  have hcF : ContDiffAt ℝ j (E.toSeedTaperHistory.outerChartHeatTrace k) y :=
    ((hs 0 k).contDiffAt hopen).of_le (by simp)
  have hcG : ContDiffAt ℝ j G y := ((hD k).contDiffAt hopen).of_le (by simp)
  have hcS : ContDiffAt ℝ j (k.1.eps ^ (1 / 2 : ℝ) • G) y :=
    show ContDiffAt ℝ j (fun y ↦ k.1.eps ^ (1 / 2 : ℝ) • G y) y from hcG.const_smul _
  have h₂ : iteratedFDeriv ℝ j (E.toSeedTaperHistory.outerChartHeatTrace k + k.1.eps ^ (1 / 2 : ℝ) • G) y =
      iteratedFDeriv ℝ j (E.toSeedTaperHistory.outerChartHeatTrace k) y +
        iteratedFDeriv ℝ j (k.1.eps ^ (1 / 2 : ℝ) • G) y := iteratedFDeriv_add_apply hcF hcS
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ h₁ j).eq_of_nhds, h₂, iteratedFDeriv_const_smul_apply hcG]
  refine (norm_add_le _ _).trans (add_le_add ((hC n j hj k y hy).trans (le_abs_self _)) ?_)
  rw [norm_smul, Real.norm_of_nonneg h₀]
  exact (mul_le_mul_of_nonneg_left ((hC' j hj k y hy).trans (le_abs_self _)) h₀).trans
    (hsmall _ k.1.eps_pos hk)

end SeedStageHistories

end NLW

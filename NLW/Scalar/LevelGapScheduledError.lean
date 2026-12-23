module

public import NLW.Scalar.LevelGapIntegratedSquares

import all NLW.Scalar.LevelPhysicalTests
import all NLW.Scalar.LevelGapNeighborSpacetime
import all NLW.Scalar.LevelGlobal
import NLW.Scalar.TerminalCoefficient
import all NLW.Scalar.LevelGapPhysicalEnergyAssembly
import all NLW.Scalar.LevelGapPhysicalLowerBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Physical signed errors on the scheduled active tail -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "GapL²" => WithLp 2 (L² × L²)

/-- The exact endpoint source density remains integrable after
multiplication by any active-count coefficient. Compact time support
restricts the coefficient to finitely many stages for each test. -/
theorem integrable_scheduled_gap_source_density
    {A t K : ℕ → ℝ}
    (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i)
    {h δ γ C a₀ b : ℝ} (hh : 0 < h) (hh₁ : h < 1)
    (hδ : 0 ≤ δ) (ha₀ : 0 ≤ a₀)
    {g : Fin 3 → Fin 3 → ST → ℝ} {B : Fin 3 → ST → ℝ} {V : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i k, ContDiff ℝ ∞ (g i k))
    (hV : ContDiff ℝ ∞ V) {Ω : Set ST} (w : weightedLevelCompactTests Ω)
    (kernels : ℕ → ST × Space → ℝ) (E : ℕ → ℝ) :
    let H := sourceScheduleScale h δ
    let N := delayedLevelCount A hs
    let q := physicalLevelTestPairs H A kernels w
    let Wplus := weightedLevelFrequencyWeight hs t K γ h δ C⁻¹
    let Wminus := weightedLevelFrequencyWeight hs t K γ h δ C
    let X := fun z : ST ↦ levelWeightedOutput (levelDelayLog h δ z.1)
      (fun ξ ↦ Real.log (Wplus (z.1, ξ))) (q 0 z.1) z.2
    let Y := fun z : ST ↦ (Wminus z)⁻¹ • weightedLevelTestFourier (physicalLevelOperator B g V b w) z
    let d := fun a ↦ E (N a) * H a ^ (1 / 4 : ℝ) *
      (lpNorm (fun ξ ↦ X (a, ξ)) 2 volume ^ 2 + lpNorm (fun ξ ↦ Y (a, ξ)) 2 volume ^ 2)
    Integrable d (volume.restrict (Ioi a₀)) := by
  intro H N q Wplus Wminus X Y d
  have hx : MemLp X 2 (sourceTailMeasure a₀) :=
    physical_level_cutoff_pair_output_memLp hs ht hA hδ hh hh₁ ha₀ w.property.1 w.property.2.1
  have hy : MemLp Y 2 (sourceTailMeasure a₀) :=
    physical_level_adjoint_memLp hs ht hA hδ ha₀ hB hg hV b w
  let u : ℝ → ℝ := fun a ↦
    lpNorm (fun ξ ↦ X (a, ξ)) 2 volume ^ 2 + lpNorm (fun ξ ↦ Y (a, ξ)) 2 volume ^ 2
  have hu : Integrable u (volume.restrict (Ioi a₀)) :=
    (integrable_lpNorm_two_sq_and_integral_eq hx).1.add (integrable_lpNorm_two_sq_and_integral_eq hy).1
  have hu₀ (a : ℝ) : 0 ≤ u a := add_nonneg (sq_nonneg _) (sq_nonneg _)
  obtain ⟨T, hT⟩ := (w.property.2.1.image continuous_fst).bddAbove
  obtain ⟨_, hP⟩ := physicalLevelOperator_test hB hg hV b w.property.1
  have huZ (a : ℝ) (ha : T < a) : u a = 0 := by
    have hz : a ∉ Prod.fst '' tsupport (w : ST → ℝ) := fun h ↦ (not_le_of_gt ha) (hT h)
    have hzp : a ∉ Prod.fst '' tsupport (physicalLevelOperator B g V b w) :=
      fun h ↦ hz (image_mono hP h)
    have hX : (fun ξ ↦ X (a, ξ)) = 0 := by
      funext ξ
      change levelWeightedOutput (levelDelayLog h δ a)
        (fun s ↦ Real.log (Wplus (a, s))) (q 0 a) ξ = _
      rw [levelWeightedOutput]
      change _ • physicalLevelCutoffPair H w (a, ξ) = 0
      rw [physicalLevelCutoffPair_eq_zero_of_time w.property.1 hz, smul_zero]
    have hY : (fun ξ ↦ Y (a, ξ)) = 0 := by
      funext ξ
      change (Wminus (a, ξ))⁻¹ • weightedLevelTestFourier _ (a, ξ) = 0
      rw [weightedLevelTestFourier_eq_zero_of_time hzp, smul_zero]
    simp only [u, hX, hY, lpNorm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
  let J := ∑ k ∈ Finset.range (N T + 1), |E k|
  have hJ : 0 ≤ J := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  have hE : Measurable E := measurable_of_countable E
  have hNm : Measurable N := measurable_level_gap_count hs
  have hHm : Continuous H :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  refine (hu.const_mul J).mono' ?_ ?_
  · exact (((hE.comp hNm).mul ((hHm.rpow_const fun a ↦
      Or.inl (mul_pos hh (Real.exp_pos _)).ne').measurable)).aestronglyMeasurable
        |>.mul hu.aestronglyMeasurable)
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with a ha
    by_cases haz : T < a
    · change ‖E (N a) * H a ^ (1 / 4 : ℝ) * u a‖ ≤ J * u a
      rw [huZ a haz, mul_zero, mul_zero, norm_zero]
    · have hNa : N a ≤ N T := monotone_delayedLevelCount hs (le_of_not_gt haz)
      have hEa : |E (N a)| ≤ J := Finset.single_le_sum (fun k _ ↦ abs_nonneg (E k))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hNa))
      have hHp : 0 ≤ H a := (mul_pos hh (Real.exp_pos _)).le
      have hH₁ : H a ≤ 1 := (mul_le_of_le_one_right hh.le
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ)
          (ha₀.trans (show a₀ < a from ha).le)))).trans hh₁.le
      have hpow : H a ^ (1 / 4 : ℝ) ≤ 1 :=
        Real.rpow_le_one hHp hH₁ (by norm_num)
      change ‖E (N a) * H a ^ (1 / 4 : ℝ) * u a‖ ≤ J * u a
      rw [norm_mul, norm_mul, Real.norm_eq_abs (E (N a)),
        Real.norm_of_nonneg (Real.rpow_nonneg hHp _), Real.norm_of_nonneg (hu₀ a)]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right (abs_nonneg _) hpow).trans hEa) (hu₀ a)


/-- The proper diagonal truncation for the actual physical potential uses
the full adjoint source in the endpoint density. The time-only fast
potential cancels in the error, so its size is absent from the budget. -/
theorem exists_scheduled_physical_gap_truncation_cost
    {r c h δ b J : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ)
    {D K width : ℕ → ℝ} (hD : ∀ n, 1 ≤ D n)
    (hK : ∀ i, 0 < K i) (hwid : ∀ i, 0 < width i) (loss : ℕ)
    {g : Fin 3 → Fin 3 → ST → ℝ} {B : Fin 3 → ST → ℝ} {W : ST → ℝ} {V₀ : ℝ → ℝ}
    (hg : ∀ j k, ContDiff ℝ ∞ (g j k)) (hB : ∀ j, ContDiff ℝ ∞ (B j))
    (hW : ContDiff ℝ ∞ W) (hV₀ : ContDiff ℝ ∞ V₀)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ j, ∑ k, g j k z * ξ j * ξ k)
    (htime : ∀ x, ContDiff ℝ 2 (fun t ↦ levelScheduleMetric g t x))
    {M : ℝ → ℝ} (hM : ∀ s, 1 ≤ M s)
    (hBs : ∀ j, LevelGapDirectionalBounds levelGapPhysicalDirections 2 (B j) (fun z ↦ M z.1))
    (hgs : ∀ j k, LevelGapDirectionalBounds levelGapPhysicalDirections 2 (g j k) (fun z ↦ M z.1))
    (hWs : ∀ z, ‖W z‖ ≤ M z.1) (hbs : ∀ s, ‖b‖ ≤ M s) :
    let H := sourceScheduleScale h δ
    let V := fun z : ST ↦ (H z.1)⁻¹ ^ 2 * V₀ (levelGapFastPhase h δ z.1) + W z
    ∃ T : ℕ → ℕ → ℝ, (∀ i n, 0 ≤ T i n) ∧
    ∀ {A t : ℕ → ℝ}, (∀ i, 0 < t i) → (∀ i, 0 ≤ A i) →
      ∀ (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
        {a : ℝ}, 0 ≤ a → H a ≤ Real.exp (-1) → M a ≤ J * ((H a) ^ loss)⁻¹ →
      let n := delayedLevelCount A hs a
      let jet := fun (x : Space) (j : Fin 3) ↦ iteratedDeriv (j : ℕ)
        (fun t ↦ levelScheduleMetric g t x) a
      ContDiff ℝ ∞ jet →
      (∀ k ≤ 2 * (n + loss + 8) + 2, ∀ x,
        ‖iteratedFDeriv ℝ k jet x‖ ≤ D n ^ k * D n / Real.sqrt (H a) ^ k) →
      ∀ {w : ST → ℝ}, ContDiff ℝ ∞ w → HasCompactSupport w →
      ∀ (γ C : ℝ) (i k : ℕ),
      let p := physicalLevelMetricComplement H g (levelTransitionLo K width i)
        (levelTransitionHi K width i)
      let P := physicalLevelOperator B g V b
      let Q := fun χ f ↦ f - physicalLevelKernelTest (physicalLevelWeylKernel χ p) f
      let comm := fun χ ↦ P (Q χ w) - Q χ (P w)
      let θ := levelRamp (A i) (Real.sqrt (A i))
      let E := fun x : Space ↦ (θ a * (comm (levelMidpointDiagonal r) (a, x) -
        comm (fun _ ↦ 1) (a, x)) : ℝ)
      let F := smoothLevel γ (δ / 32) A t k a
      let kernels := levelPhysicalCutoffKernels r H g (levelTransitionLo K width)
        (levelTransitionHi K width)
      let q := physicalLevelTestPairs H A kernels w
      let X := lpNorm (levelWeightedOutput (levelDelayLog h δ a)
        (fun ξ ↦ Real.log (weightedLevelFrequencyWeight hs t K γ h δ C⁻¹ (a, ξ))) (q 0 a))
        2 volume
      let Y := lpNorm (fun ξ ↦ (weightedLevelFrequencyWeight hs t K γ h δ C (a, ξ))⁻¹ •
        weightedLevelTestFourier (P w) (a, ξ)) 2 volume
      Integrable (fun x ↦ (E x : ℂ)) ∧ MemLp (𝓕 (fun x ↦ (E x : ℂ))) 2 volume ∧
        (Real.exp (-F) * lpNorm (𝓕 (fun x ↦ (E x : ℂ))) 2 volume) ^ 2 ≤
          T i n * (H a ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)) := by
  intro H V
  choose E hE hcost using fun i n ↦
    exists_scheduled_level_gap_truncation_error (J := J) hr hc (hD n)
      (K := K) (width := width) i n loss (hK i) (hwid i) δ hδ.le
  refine ⟨fun i n ↦ 2 * E i n ^ 2, fun i n ↦ by positivity, ?_⟩
  intro A t ht hA hs a ha hsmall hMa n jet hjet hjetB w hw hwc γ C i k p P Q comm θ e F kernels q X Y
  have hHs : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHp (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hV : ContDiff ℝ ∞ V := by
    have hv : ContDiff ℝ ∞ (fun a ↦ (H a)⁻¹ ^ 2 * V₀ (levelGapFastPhase h δ a)) :=
      ((hHs.inv fun a ↦ (hHp a).ne').pow 2).mul (hV₀.comp (contDiff_levelGapFastPhase hh hδ))
    exact (hv.comp contDiff_fst).add hW
  have hwts := physical_gap_scheduled_source_slice_norms (K := K) (width := width)
    (γ := γ) (C := C) (r := r) (b := b) hs ht hA hh hh₁ hδ.le ha hB hg hV hw hwc
  obtain ⟨hu, hud, hU, hX, hY⟩ := hwts
  change X = _ at hX
  change Y = _ at hY
  let U := fun ξ ↦ weightedLevelTestFourier (P w) (a, ξ)
  obtain ⟨heI, heL, heB⟩ := hcost i n hh ha hh₁ hsmall A t hs hA ht rfl
    hB hg hW hw hwc hell htime hjet hjetB hM hMa hBs hgs hWs hbs (U := U) hu hud hU k
  obtain ⟨hlo, hl, hi, _, _⟩ := levelTransition_bounds (hK i) (hwid i)
  have hsub := level_gap_free_and_proper_sub_fast_potential (b := b) (r := r)
    (V₀ := V₀) hh hδ hc ((half_pos (hK i)).le.trans hlo.le) (hl.trans hi) hB hg hW hV₀ hw hwc hell
  let eW (x : Space) : ℂ := (θ a *
    ((physicalLevelOperator B g W b (Q (levelMidpointDiagonal r) w) (a, x) -
        Q (levelMidpointDiagonal r) (physicalLevelOperator B g W b w) (a, x)) -
      (physicalLevelOperator B g W b (Q (fun _ ↦ 1) w) (a, x) -
        Q (fun _ ↦ 1) (physicalLevelOperator B g W b w) (a, x))) : ℝ)
  have heq (x : Space) : (e x : ℂ) = eW x := by
    exact congrArg (fun f : ST → ℝ ↦ ((θ a * f (a, x) : ℝ) : ℂ)) hsub
  have heqf := funext heq
  rw [heqf]
  refine ⟨heI, heL, ?_⟩
  have hbnd : Real.exp (-F) * lpNorm (𝓕 eW) 2 volume ≤ E i n * H a ^ 3 * (X + Y) := by
    rw [hX, hY]
    exact heB
  have hsq := pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le lpNorm_nonneg) hbnd 2
  have hP : H a ^ (6 : ℕ) ≤ H a ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (hHp a)
      (hsmall.trans (Real.exp_le_one_iff.mpr (by norm_num))) (by norm_num)
  have hxy : (X + Y) ^ 2 ≤ 2 * (X ^ 2 + Y ^ 2) := by nlinarith only [sq_nonneg (X - Y)]
  refine hsq.trans ?_
  calc
    _ = E i n ^ 2 * (H a ^ (6 : ℕ) * (X + Y) ^ 2) := by ring
    _ ≤ E i n ^ 2 * (H a ^ (1 / 4 : ℝ) * (2 * (X ^ 2 + Y ^ 2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hP hxy (sq_nonneg _)
        (Real.rpow_nonneg (hHp a).le _)) (sq_nonneg _)
    _ = _ := by ring


/-- A diagonal error for the scheduled ramp is integrable on the active
tail with the budget of the exact active count. The same budget works
for both neighboring weights and for level zero. -/
theorem exists_scheduled_physical_gap_truncation_tail_cost
    {r c h δ b J : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hh : 0 < h) (hh₁ : h < 1) (hδ : 0 < δ)
    {D K width : ℕ → ℝ} (hD : ∀ n, 1 ≤ D n)
    (hK : ∀ i, 0 < K i) (hwid : ∀ i, 0 < width i) (loss : ℕ)
    {g : Fin 3 → Fin 3 → ST → ℝ} {B : Fin 3 → ST → ℝ} {W : ST → ℝ} {V₀ : ℝ → ℝ}
    (hg : ∀ j k, ContDiff ℝ ∞ (g j k)) (hB : ∀ j, ContDiff ℝ ∞ (B j))
    (hW : ContDiff ℝ ∞ W) (hV₀ : ContDiff ℝ ∞ V₀)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ j, ∑ k, g j k z * ξ j * ξ k)
    (htime : ∀ x, ContDiff ℝ 2 (fun t ↦ levelScheduleMetric g t x))
    {M : ℝ → ℝ} (hM : ∀ s, 1 ≤ M s)
    (hBs : ∀ j, LevelGapDirectionalBounds levelGapPhysicalDirections 2 (B j) (fun z ↦ M z.1))
    (hgs : ∀ j k, LevelGapDirectionalBounds levelGapPhysicalDirections 2 (g j k) (fun z ↦ M z.1))
    (hWs : ∀ z, ‖W z‖ ≤ M z.1) (hbs : ∀ s, ‖b‖ ≤ M s)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hscale : ∀ a > a₀, sourceScheduleScale h δ a ≤ Real.exp (-1))
    (hMa : ∀ a > a₀, M a ≤ J * ((sourceScheduleScale h δ a) ^ loss)⁻¹) :
    let H := sourceScheduleScale h δ
    let V := fun z : ST ↦ (H z.1)⁻¹ ^ 2 * V₀ (levelGapFastPhase h δ z.1) + W z
    ∃ T : ℕ → ℝ, (∀ n, 0 ≤ T n) ∧
    ∀ {A t : ℕ → ℝ}, (∀ j, 0 < t j) → (∀ j, 0 < A j) →
      ∀ (hs : Tendsto (fun j ↦ A j - Real.sqrt (A j)) atTop atTop),
      Monotone (fun j ↦ A j - Real.sqrt (A j)) →
      let N := delayedLevelCount A hs
      (∀ a > a₀,
        let jet := fun (x : Space) (j : Fin 3) ↦ iteratedDeriv (j : ℕ)
          (fun t ↦ levelScheduleMetric g t x) a
        ContDiff ℝ ∞ jet ∧
          ∀ k ≤ 2 * (N a + loss + 8) + 2, ∀ x,
            ‖iteratedFDeriv ℝ k jet x‖ ≤ D (N a) ^ k * D (N a) / Real.sqrt (H a) ^ k) →
      ∀ {Ω : Set ST} (w : weightedLevelCompactTests Ω) (γ C : ℝ) (i k : ℕ),
      let p := physicalLevelMetricComplement H g (levelTransitionLo K width i)
        (levelTransitionHi K width i)
      let P := physicalLevelOperator B g V b
      let Q := fun χ f ↦ f - physicalLevelKernelTest (physicalLevelWeylKernel χ p) f
      let comm := fun χ ↦ P (Q χ w) - Q χ (P w)
      let θ := levelRamp (A i) (Real.sqrt (A i))
      let E := fun z : ST ↦ θ z.1 * (comm (levelMidpointDiagonal r) z - comm (fun _ ↦ 1) z)
      let F := smoothLevel γ (δ / 32) A t k
      let f := weightedLevelTestFourier (physicalLevelWeightedTest F E)
      let kernels := levelPhysicalCutoffKernels r H g (levelTransitionLo K width)
        (levelTransitionHi K width)
      let q := physicalLevelTestPairs H A kernels w
      let X := fun z : ST ↦ levelWeightedOutput (levelDelayLog h δ z.1)
        (fun ξ ↦ Real.log (weightedLevelFrequencyWeight hs t K γ h δ C⁻¹ (z.1, ξ))) (q 0 z.1) z.2
      let Y := fun z : ST ↦ (weightedLevelFrequencyWeight hs t K γ h δ C z)⁻¹ •
        weightedLevelTestFourier (P w) z
      let density := fun a ↦ T (N a - 1) * H a ^ (1 / 4 : ℝ) *
        (lpNorm (fun ξ ↦ X (a, ξ)) 2 volume ^ 2 +
          lpNorm (fun ξ ↦ Y (a, ξ)) 2 volume ^ 2)
      let μ := (volume : Measure ℝ).restrict (Ioi a₀)
      let S := {a | i < N a}
      MemLp f 2 (sourceTailMeasure a₀) ∧
      Integrable (fun a ↦ lpNorm (fun ξ ↦ f (a, ξ)) 2 volume ^ 2) μ ∧
        lpNorm f 2 (sourceTailMeasure a₀) ^ 2 ≤ ∫ a in S, density a ∂μ := by
  intro H V
  obtain ⟨Cstage, hCstage, hcost⟩ := exists_scheduled_physical_gap_truncation_cost hr hc hh hh₁.le hδ
    hD hK hwid loss hg hB hW hV₀ hell htime hM hBs hgs hWs hbs (J := J)
  refine ⟨fun n ↦ ∑ j ∈ Finset.range (n + 1), Cstage j (n + 1),
    fun n ↦ Finset.sum_nonneg fun j _ ↦ hCstage j (n + 1), ?_⟩
  intro A t ht hA hs hmono N hjets Ω w γ C i k p P Q comm θ E F f kernels q X Y density μ S
  have hSm : MeasurableSet S :=
    measurableSet_lt measurable_const (measurable_level_gap_count hs)
  have hma : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hVtime : ContDiff ℝ ∞ (fun a ↦ (H a)⁻¹ ^ 2 * V₀ (levelGapFastPhase h δ a)) :=
    ((hma.inv fun a ↦ (mul_pos hh (Real.exp_pos _)).ne').pow 2).mul
      (hV₀.comp (contDiff_levelGapFastPhase hh hδ))
  have hV : ContDiff ℝ ∞ V := (hVtime.comp contDiff_fst).add hW
  have hi := integrable_scheduled_gap_source_density (b := b)
    (K := K) (C := C) (γ := γ) hs ht (fun j ↦ (hA j).le) hh hh₁ hδ.le ha₀
    hB hg hV w kernels (fun n ↦ ∑ j ∈ Finset.range (n - 1 + 1), Cstage j (n - 1 + 1))
  change Integrable density μ at hi
  obtain ⟨hlo, hl, hhi, _, _⟩ := levelTransition_bounds (hK i) (hwid i)
  have hkernel (χ : Space → ℝ) (hχ : ContDiff ℝ ∞ χ) :
      ContDiff ℝ ∞ (physicalLevelWeylKernel χ p) :=
    contDiff_physicalLevelMetricWeylKernel hχ hma (fun a ↦ mul_pos hh (Real.exp_pos _))
      hg hc hell ((half_pos (hK i)).le.trans hlo.le) (hl.trans hhi)
  have hw := w.property.1
  have hwc := w.property.2.1
  have hsmooth (χ : Space → ℝ) (hχ : ContDiff ℝ ∞ χ) : ContDiff ℝ ∞ (comm χ) := by
    have hQ : ContDiff ℝ ∞ (Q χ w) :=
      hw.sub (contDiff_physicalLevelKernelTest (hkernel χ hχ) hw hwc)
    obtain ⟨hP, hPs⟩ := physicalLevelOperator_test hB hg hV b hw
    have hPc := hwc.of_isClosed_subset (isClosed_tsupport _) hPs
    exact (physicalLevelOperator_test hB hg hV b hQ).1.sub
      (hP.sub (contDiff_physicalLevelKernelTest (hkernel χ hχ) hP hPc))
  have hEm : Measurable E := ((contDiff_levelRamp _ _).continuous.measurable.comp measurable_fst).mul
    ((hsmooth _ (contDiff_levelMidpointDiagonal r)).sub (hsmooth _ contDiff_const)).continuous.measurable
  have hFm : Measurable F := (contDiff_smoothLevel _ _ _ _ _).continuous.measurable
  have hf : Measurable f := measurable_fourier_spatial_slices (u := fun a x ↦
      ((physicalLevelWeightedTest F E (a, x) : ℝ) : ℂ))
    (Complex.continuous_ofReal.measurable.comp
      ((Real.measurable_exp.comp (hFm.comp measurable_fst).neg).mul hEm))
  let df := fun a ↦ lpNorm (fun ξ ↦ f (a, ξ)) 2 volume ^ 2
  have hdf : Measurable df := by
    have hm : Measurable (fun a ↦ ∫ ξ, ‖f (a, ξ)‖ ^ (2 : ℕ) ∂volume) :=
      (hf.norm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable
    convert hm using 1
    funext a
    exact lpNorm_two_sq_eq_integral_of_aeStronglyMeasurable
      (hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hdom (a : ℝ) (ha : a₀ < a) :
      MemLp (fun ξ ↦ f (a, ξ)) 2 volume ∧ df a ≤ S.indicator density a := by
    by_cases haS : a ∈ S
    · obtain ⟨hjet, hjetB⟩ := hjets a ha
      obtain ⟨hiE, hLE, hbound⟩ := hcost ht (fun j ↦ (hA j).le) hs (ha₀.trans ha.le)
        (hscale a ha) (hMa a ha) hjet hjetB hw hwc γ C i k
      change (Real.exp (-F a) * lpNorm (𝓕 (fun x ↦ (E (a, x) : ℂ))) 2 volume) ^ 2 ≤ _ at hbound
      have hev := fourier_gap_weighted_slice F E a
      change (fun ξ ↦ f (a, ξ)) = _ at hev
      refine ⟨hev ▸ hLE.const_smul (Real.exp (-F a)), ?_⟩
      rw [indicator_of_mem haS]
      dsimp only [df]
      rw [hev, lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine hbound.trans ?_
      have hNa : (N a - 1 + 1) = N a := Nat.sub_add_cancel
        (show 1 ≤ N a from (Nat.zero_le i).trans_lt (show i < N a from haS))
      have hC : Cstage i (N a) ≤ ∑ j ∈ Finset.range (N a), Cstage j (N a) :=
        Finset.single_le_sum (fun j _ ↦ hCstage j (N a)) (Finset.mem_range.mpr haS)
      dsimp only [density]
      rw [hNa, mul_assoc]
      exact mul_le_mul_of_nonneg_right hC
        (mul_nonneg (Real.rpow_nonneg (mul_pos hh (Real.exp_pos _)).le _)
          (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    · have hN : N a ≤ i := le_of_not_gt haS
      have hinactive : i ∉ sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hs a := by
        rw [sourceActiveLevels_eq_range hs hmono, Finset.mem_range]
        exact not_lt_of_ge hN
      have haI : a ≤ A i - Real.sqrt (A i) :=
        (lt_of_not_ge fun h ↦ hinactive (mem_sourceActiveLevels.mpr h)).le
      have hzero (ξ : Space) : f (a, ξ) = 0 := by
        simp only [f, weightedLevelTestFourier, physicalLevelWeightedTest, E, θ,
          levelRamp_eq_zero (Real.sqrt_pos.mpr (hA i)) haI, zero_mul, mul_zero,
          Complex.ofReal_zero, Real.fourier_eq, smul_zero, integral_zero]
      have hz : (fun ξ ↦ f (a, ξ)) = (0 : Space → ℂ) := funext hzero
      rw [hz]
      refine ⟨MemLp.zero, ?_⟩
      simp only [df, hz, indicator_of_notMem haS, lpNorm_zero, zero_pow (by decide : 2 ≠ 0),
        le_refl]
  have hae : ∀ᵐ a ∂μ, MemLp (fun ξ ↦ f (a, ξ)) 2 volume ∧ df a ≤ S.indicator density a := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with a ha
    exact hdom a ha
  have hI : Integrable df μ := (hi.indicator hSm).mono' hdf.aestronglyMeasurable (hae.mono fun a ha ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact ha.2)
  have hnorm (a : ℝ) : df a = ∫ ξ, ‖f (a, ξ)‖ ^ (2 : ℕ) ∂volume :=
      lpNorm_two_sq_eq_integral_of_aeStronglyMeasurable
        (hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hsq : Integrable (fun z ↦ ‖f z‖ ^ (2 : ℕ)) (μ.prod volume) := by
    apply (integrable_prod_iff (hf.norm.pow_const 2).aestronglyMeasurable).2
    refine ⟨hae.mono fun _ ha ↦ ha.1.integrable_norm_pow two_ne_zero, ?_⟩
    refine hI.congr (.of_forall fun a ↦ (hnorm a).trans ?_)
    exact integral_congr_ae (.of_forall fun ξ ↦ (Real.norm_of_nonneg (sq_nonneg _)).symm)
  have hfL : MemLp f 2 (sourceTailMeasure a₀) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr hsq
  have hEq := (integrable_lpNorm_two_sq_and_integral_eq hfL).2
  have hNorm : ‖hfL.toLp f‖ = lpNorm f 2 (sourceTailMeasure a₀) := by
    rw [Lp.norm_toLp, toReal_eLpNorm]
  have hSpace : (∫ a, df a ∂μ) = lpNorm f 2 (sourceTailMeasure a₀) ^ 2 :=
    hEq.trans (congrArg (fun t : ℝ ↦ t ^ 2) hNorm)
  refine ⟨hfL, hI, hSpace.symm.trans_le ?_⟩
  exact (integral_mono_ae hI (hi.indicator hSm) (hae.mono fun _ ha ↦ ha.2)).trans_eq
    (integral_indicator hSm)


/-- An actual physical block appearing in the signed energy has its
quadratic pairing bounded by the low and high moments of its annular
Fourier amplitude. The annular projection is applied to the physical rows. -/
theorem physical_gap_annular_block_pairing_le
    {q : GapMatrixShiftKernel} {H K C : ℝ}
    (hH : 0 < H) (hK : 0 < K) (hC : 1 ≤ C)
    (Q : Fin 2 → Fin 2 → L² →L[ℂ] L²)
    (hQ : ∀ i j u, Q i j u =ᵐ[volume]
      weylFourierOp q.measure (fun z ξ ↦ q.amplitude z ξ i j) u)
    (hqm : ∀ i j, Measurable (Function.uncurry fun z ξ ↦ q.amplitude z ξ i j))
    {E : Space → ℝ} (hEm : Measurable E) (hEi : Integrable E q.measure)
    (hE : ∀ i j z ξ, ‖q.amplitude z ξ i j‖ ≤ E z)
    (hband : ∀ i j z ξ, q.amplitude z ξ i j ≠ 0 → ξ ∈ annularBand H K C)
    (n : ℕ) (hEn : Integrable (fun z ↦ ‖z‖ ^ n * E z) q.measure)
    (z : GapL²) :
    let G := enlargedThresholdProjection C H K
    |inner ℝ z (levelGapWeylBlock Q z)| ≤
      2 * (∫ z, E z ∂q.measure) * (‖G z.fst‖ ^ 2 + ‖G z.snd‖ ^ 2) +
      2 * ((K / (2 * C))⁻¹ ^ n * (∫ z, ‖z‖ ^ n * E z ∂q.measure)) * H ^ n *
        (‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2) := by
  intro G
  let L := ∫ z, E z ∂q.measure
  let M := (K / (2 * C))⁻¹ ^ n * (∫ z, ‖z‖ ^ n * E z ∂q.measure) * H ^ n
  let : SFinite q.measure := inferInstance
  have hblock (i j : Fin 2) (u v : L²) :
      let P := levelGapFrequencyProjection (measurableSet_enlargedAnnularBand H K C)
      ‖inner ℂ v (Q i j u)‖ ≤ L / 2 * (‖P v‖ ^ 2 + ‖P u‖ ^ 2) +
        M / 2 * (‖v‖ ^ 2 + ‖u‖ ^ 2) := by
    obtain ⟨Q₀, hrep, hu⟩ := exists_level_gap_order_zero_annular_pairing hH hK hC
      (hqm i j) hEm hEi (hE i j) (hband i j) n hEn
    have he := Lp.ext ((hQ i j u).trans (hrep u).symm)
    rw [he]
    simpa only [L, M, div_mul_eq_mul_div] using hu u v
  refine (level_gap_weyl_block_quadratic_bound Q z hblock).trans_eq ?_
  dsimp only [L, M, G]
  ring

/-- The differentiated ramp contribution to the physical energy has a
stage-uniform local coefficient and the same separated moment as the
undifferentiated cutoff block. -/
theorem exists_scheduled_gap_ramp_pairing_budget
    {h δ γ : ℝ} (hh : 0 < h) (hδ : 0 ≤ δ)
    {K widths : ℕ → ℝ} (hK : ∀ i, 0 < K i)
    {C : ℝ} (hC : 1 ≤ C) :
    ∃ D : ℕ → ℝ, (∀ i, 0 < D i) ∧
      ∀ {A : ℕ → ℝ} (_hA : ∀ i, 4 < A i) (i : ℕ) (a : ℝ)
        (q : GapMatrixShiftKernel) (Q : Fin 2 → Fin 2 → L² →L[ℂ] L²)
        (E : Space → ℝ) (n : ℕ) (z : GapL²),
        let H := sourceScheduleScale h δ
        let r := levelRamp (A i) (Real.sqrt (A i))
        let F := smoothLevel γ (δ / 32) A widths i
        let w := Real.exp (-2 * F a) * H a ^ (1 / 2 : ℝ)
        let W' := (2 * r a * deriv r a - r a ^ 2 * (2 * deriv F a + δ / 2)) * w
        let G := enlargedThresholdProjection C (H a) (K i)
        (∀ j k u, Q j k u =ᵐ[volume] weylFourierOp q.measure (fun z ξ ↦ q.amplitude z ξ j k) u) →
        (∀ j k, Measurable (Function.uncurry fun z ξ ↦ q.amplitude z ξ j k)) →
        Measurable E → Integrable E q.measure →
        (∀ j k z ξ, ‖q.amplitude z ξ j k‖ ≤ E z) →
        (∀ j k z ξ, q.amplitude z ξ j k ≠ 0 → ξ ∈ annularBand (H a) (K i) C) →
        Integrable (fun z ↦ ‖z‖ ^ n * E z) q.measure →
        |W' * inner ℝ z (levelGapWeylBlock Q z)| ≤
          D i * w * ((∫ z, E z ∂q.measure) * (‖G z.fst‖ ^ 2 + ‖G z.snd‖ ^ 2) +
            ((K i / (2 * C))⁻¹ ^ n * (∫ z, ‖z‖ ^ n * E z ∂q.measure)) * H a ^ n *
              (‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2)) := by
  obtain ⟨M, hM, hRamp⟩ := level_ramp_deriv_bounds
  let L (i : ℕ) : ℝ := |γ| + (i : ℝ) * (δ / 32)
  let D (i : ℕ) : ℝ := 2 * M + 2 * L i + |δ| / 2
  refine ⟨fun i ↦ 2 * D i, fun i ↦ by dsimp only [D, L]; positivity, ?_⟩
  intro A hA i a q Q E n z H r F w W' G hQ hqm hE hEi hb hs hEn
  have hH : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hr : |r a| ≤ 1 := (abs_of_nonneg (Real.smoothTransition.nonneg _)).trans_le
    (Real.smoothTransition.le_one _)
  have hRa : 1 ≤ Real.sqrt (A i) := by
    exact (Real.le_sqrt (by norm_num) (by linarith only [hA i])).2 (by linarith only [hA i])
  have hr' : |deriv r a| ≤ M :=
    (hRamp (A i) (Real.sqrt (A i)) a (zero_lt_one.trans_le hRa)).1.trans (div_le_self hM.le hRa)
  obtain ⟨hl, hu⟩ := deriv_smoothLevel_mem_Icc (show 0 ≤ δ / 32 by positivity) A widths i a
  have hF : |deriv F a| ≤ L i := by
    rw [abs_le]
    change γ ≤ deriv F a at hl
    change deriv F a ≤ γ + (i : ℝ) * (δ / 32) at hu
    exact ⟨(neg_le_neg (le_add_of_nonneg_right (show 0 ≤ (i : ℝ) * (δ / 32) by positivity))).trans
      ((neg_abs_le γ).trans hl), hu.trans (add_le_add_left (le_abs_self γ) _ )⟩
  have hweight : |W'| ≤ D i * w := abs_level_gap_weight_derivative_le hH.le hr hr' hF
  have hblock := physical_gap_annular_block_pairing_le hH (hK i) hC Q hQ hqm hE hEi hb hs n hEn z
  rw [abs_mul]
  refine (mul_le_mul hweight hblock (abs_nonneg _) (mul_nonneg ?_ ?_)).trans_eq ?_
  · dsimp only [D, L]
    positivity
  · exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hH.le _)
  · dsimp only [G]
    ring


/-- The signed energy of an actual physical row can be integrated on
the common neighboring active tail. Its ramp kills the full error
before activation and the test support kills it beyond the window. -/
theorem physical_gap_signed_error_integral_eq_neighbor_tail
    {A widths : ℕ → ℝ}
    (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (hmono : Monotone (fun i ↦ A i - Real.sqrt (A i))) (hA : ∀ i, 0 < A i)
    {h δ γ a b : ℝ} (hab : a ≤ b)
    {B : Fin 3 → ST → ℝ} {w : ST → ℝ} (hw : ContDiff ℝ ∞ w)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hb : ∀ t > b, ∀ y, (t, y) ∉ tsupport w)
    (p₁ p₂ : 𝓢(ST, ℂ))
    (hp₁ : ∀ t y, p₁ (t, y) = ((sourceScheduleScale h δ t)⁻¹ * w (t, y) : ℝ))
    (hp₂ : ∀ t y, p₂ (t, y) = (scalarTransport (fun j ↦ B j ∘ levelPhysicalCoordinates)
      (w ∘ levelPhysicalCoordinates) (scalarSliceMap t y) : ℝ))
    (Az AstarQz Bz BQz u : ℝ → GapL²) (p : Fin 4 → ℝ → GapL²)
    (Q Qslow C R : ℝ → GapL² →L[ℝ] GapL²)
    (i j : ℕ) (hnear : j ≤ i + 1) :
    let H := sourceScheduleScale h δ
    let r := levelRamp (A i) (Real.sqrt (A i))
    let F := smoothLevel γ (δ / 32) A widths i
    let z : ℝ → GapL² := fun t ↦ WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ t, spacetimeSchwartzSliceL2 p₂ t)
    let e := physicalGapSignedError H r F δ z Az AstarQz Bz BQz u p Q Qslow C R
    let S := {t | max j 1 ≤ delayedLevelCount A hs t}
    let μ := (volume : Measure ℝ).restrict (Ioi a)
    IntervalIntegrable e volume a b →
    Integrable e (μ.restrict S) ∧ (∫ t in a..b, e t) = ∫ t in S, e t ∂μ := by
  intro H r F z e S μ he
  apply level_gap_integral_eq_active_tail_of_support hab he
  · intro t _ ht
    have hNt : delayedLevelCount A hs t ≤ i := by
      apply Nat.lt_succ_iff.mp
      exact (lt_of_not_ge ht).trans_le (max_le hnear (Nat.succ_le_succ (Nat.zero_le i)))
    have hinactive : i ∉ sourceActiveLevels (fun k ↦ A k - Real.sqrt (A k)) hs t := by
      rw [sourceActiveLevels_eq_range hs hmono, Finset.mem_range]
      exact not_lt_of_ge hNt
    have hStart : t ≤ A i - Real.sqrt (A i) :=
      (lt_of_not_ge fun h ↦ hinactive (mem_sourceActiveLevels.mpr h)).le
    exact physical_gap_signed_error_eq_zero_before_start H F δ z Az AstarQz Bz BQz u p Q Qslow C R
      (Real.sqrt_pos.mpr (hA i)) hStart
  · intro t ht
    have hz : z t = 0 := physical_gap_rows_eq_zero_of_time hw h δ t p₁ p₂ hp₁ hp₂ hB (hb t ht)
    exact physical_gap_signed_error_eq_zero_of_rows_eq_zero H r F δ z Az AstarQz Bz BQz u p Q Qslow C R hz

end NLW

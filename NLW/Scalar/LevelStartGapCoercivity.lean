module

public import NLW.Scalar.LevelTestBudget

import all NLW.Scalar.LevelAdjointNormComparison
import NLW.Scalar.LevelPhysicalTests
import Mathlib.Tactic.Positivity

/-! # Coercivity on the common schedule's ramp-start half-lines -/

public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3

/-- The common schedule's gap orders the two ramp starts, so the positive-level
weighted difference is supported on the closed half-line at its first ramp. -/
theorem tsupport_physicalLevelWeightedTest_transition_of_start_gap
    {A t K width : ℕ → ℝ} {r : ℝ} {H f : ℝ → ℝ}
    {g : Fin 3 → Fin 3 → ST → ℝ} (w : ST → ℝ) (i : ℕ)
    (hA : ∀ k, 0 < A k) (ht : ∀ k, 0 < t k)
    (hgap : ∀ k, A k + t k + 10 ≤ A (k + 1) - Real.sqrt (A (k + 1))) :
    tsupport (physicalLevelWeightedTest f
      (physicalLevelCutoffDifference r H g (levelTransitionLo K width)
        (levelTransitionHi K width) A (i + 1) w))
      ⊆ Prod.fst ⁻¹' Ici (A i - Real.sqrt (A i)) :=
  tsupport_physicalLevelWeightedTest_cutoffDifference_late r H f g
    (levelTransitionLo K width) (levelTransitionHi K width) A i w (hA i) (hA (i + 1))
    (monotone_smoothStageStart ht hgap (Nat.le_succ i))

/-- The Cartesian version of the weighted difference has the same time lower
bound, since the physical coordinate map preserves time. -/
private theorem levelCoordinateTest_tsupport_subset {u : ST → ℝ} :
    tsupport (levelCoordinateTest u) ⊆ levelPhysicalCoordinates ⁻¹' tsupport u := by
  apply closure_minimal _ ((isClosed_tsupport _).preimage levelPhysicalCoordinates.continuous)
  intro x hx
  exact subset_tsupport _ (fun h ↦ hx (Complex.ofReal_eq_zero.mpr h))

/-- A logarithmic scale budget at half-center gives strict scale smallness
throughout the ramp-start half-line. -/
theorem sourceScheduleScale_lt_of_ramp_start {A : ℕ → ℝ} {h δ η a : ℝ} {i : ℕ}
    (hh : 0 < h) (hδ : 0 ≤ δ) (hη : 0 < η) (hA : 4 < A i)
    (hlog : Real.log (1 / η) < levelDelayLog h δ (A i / 2))
    (ha : A i - Real.sqrt (A i) ≤ a) :
    sourceScheduleScale h δ a < η :=
  sourceScheduleScale_lt_of_levelEstimateStart hh hδ hη hA hlog
    ((levelEstimateStart_mem_Ioo hA).2.le.trans ha)

/-- The frozen large-shift estimate applies to the actual positive-level test
using scale and curvature bounds on its ramp-start half-line. -/
theorem AdjointProfiles.level_succ_large_coercivity_of_start_gap
    {P : ℝ} (F : AdjointProfiles 3 P)
    {δ Ωε J b γ η C₀ : ℝ} {Ω : Fin 2 → ℝ}
    (U : Set (Fin 3 → ℝ)) (i : ℕ) (hδ : 0 < δ)
    (hF : F.EnergyBounds δ Ω Ωε J) (hC₀ : 0 < C₀)
    (frozen : ∀ h > 0, ∀ θ c,
      c ∈ Icc (b + γ) (b + γ + (i + 1 : ℕ) * (δ / 32)) → ∀ w : CT → ℂ,
      IsAdjointTest U w → (∀ x ∈ tsupport w, carrierScale h δ x.1 < η) →
      adjointLargeNorm (carrierScale h δ) w ≤
        C₀ * (scalarL2Norm (F.operator δ Ω Ωε h θ c w) +
          adjointLowNorm (carrierScale h δ) w)) :
    ∃ τ > (0 : ℝ), ∀ {h d R c : ℝ} {x₀ : Space} {T : Set ℝ}
      {K width A t : ℕ → ℝ} {w : ST → ℝ} (θ : Fin 2 → AddCircle P),
      0 < h → 0 < d → IsCompact T → T ⊆ Ioi 0 →
      (∀ x : CT, (levelPhysicalCoordinates x).2 ∈ Metric.closedBall x₀ (R + d) → x.2 ∈ U) →
      (∀ k, 0 < K k) → (∀ k, 0 < width k) → (∀ k, 0 < A k) → (∀ k, 0 < t k) →
      (∀ k, A k + t k + 10 ≤ A (k + 1) - Real.sqrt (A (k + 1))) →
      (∀ a ≥ A i - Real.sqrt (A i), sourceScheduleScale h δ a < η) →
      (∀ a ≥ A i - Real.sqrt (A i),
        |deriv (deriv (smoothLevel γ (δ / 32) A t (i + 1))) a| < τ) →
      0 < c →
      (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤
        ∑ k, ∑ l, F.b δ Ω Ωε h θ k l (levelPhysicalCoordinates.symm z) * ξ k * ξ l) →
      ContDiff ℝ ∞ w → HasCompactSupport w →
      tsupport w ⊆ T ×ˢ Metric.closedBall x₀ R →
      let H := sourceScheduleScale h δ
      let g := fun k l ↦ F.b δ Ω Ωε h θ k l ∘ levelPhysicalCoordinates.symm
      let f := smoothLevel γ (δ / 32) A t (i + 1)
      let v := physicalLevelCutoffDifference d H g (levelTransitionLo K width)
        (levelTransitionHi K width) A (i + 1) w
      let u := levelCoordinateTest (physicalLevelWeightedTest f v)
      adjointLargeNorm H u ≤ 6 * C₀ *
        (scalarL2Norm (F.variableOperator δ Ω Ωε h θ (fun a ↦ b + deriv f a) u) +
          adjointLowNorm H u) := by
  obtain ⟨_, _, hτ, estimate⟩ := F.large_variable_coercivity_of_constant U hF hC₀ frozen
  refine ⟨_, hτ, ?_⟩
  intro h d R c x₀ T K width A t w θ hh hd hT hTime hball hK hwid hA ht hgap hscale hcurv
    hc hEll hw hwc hws H g f v u
  have hH : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHp (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hg (k l : Fin 3) : ContDiff ℝ ∞ (g k l) :=
    (hF.smooth_metric h hh θ k l).comp levelPhysicalCoordinates.symm.contDiff
  have hbounds (k : ℕ) := levelTransition_bounds (hK k) (hwid k)
  obtain ⟨hu, huc, hus⟩ := physicalLevelWeightedTest_cutoffDifference_test
    hd hT hH hHp hg hc hEll (fun k ↦ (half_pos (hK k)).le.trans (hbounds k).1.le)
    (fun k ↦ (hbounds k).2.1.trans (hbounds k).2.2.1)
    (contDiff_smoothLevel γ (δ / 32) A t (i + 1)) hw hwc hws (i + 1)
  have htest : IsAdjointTest U u := isAdjointTest_levelCoordinateTest hTime hball hu huc hus
  have hlate := tsupport_physicalLevelWeightedTest_transition_of_start_gap
    (K := K) (width := width) (r := d) (H := H) (g := g) (f := f) w i hA ht hgap
  have htail (x : CT) (hx : x ∈ tsupport u) : A i - Real.sqrt (A i) ≤ x.1 :=
    hlate (levelCoordinateTest_tsupport_subset hx)
  have hf : ContDiff ℝ ∞ f := contDiff_smoothLevel γ (δ / 32) A t (i + 1)
  have hfd := (contDiff_infty_iff_deriv.mp hf).2
  have hs : ContDiff ℝ 1 (fun a ↦ b + deriv f a) :=
    (contDiff_const.add hfd).of_le (by simp)
  refine estimate h hh θ (A i - Real.sqrt (A i)) (fun a ↦ b + deriv f a)
    hs ?_ ?_ u htest htail (fun x hx ↦ hscale x.1 (htail x hx))
  · intro a _
    have hν : 0 ≤ δ / 32 := div_nonneg hδ.le (by norm_num)
    obtain ⟨hl, hr⟩ := deriv_smoothLevel_mem_Icc hν A t (i + 1) a
    exact ⟨add_le_add le_rfl hl, (add_le_add le_rfl hr).trans_eq (add_assoc _ _ _).symm⟩
  · intro a ha
    rw [deriv_const_add]
    exact (hcurv a ha).le

/-- Convert the Cartesian residual into the sum of the Fourier forcing and
commutator on the source tail. The conjugation identity holds for all centers
and widths. -/
theorem physicalLevelTransition_adjoint_forcing_norm_of_support
    {r R c γ δ b a₀ : ℝ} {x₀ : Space} {T : Set ℝ} {H : ℝ → ℝ}
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
    {K width A t : ℕ → ℝ}
    (hr : 0 < r) (hT : IsCompact T) (hTime : T ⊆ Ioi a₀)
    (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i k, ContDiff ℝ ∞ (g i k))
    (hV : ContDiff ℝ ∞ V) (hc : 0 < c)
    (hEll : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, g i k z * ξ i * ξ k)
    (hK : ∀ i, 0 < K i) (hwidth : ∀ i, 0 < width i)
    (w : weightedLevelCompactTests (T ×ˢ Metric.closedBall x₀ R)) (j : ℕ) :
    let F := smoothLevel γ (δ / 32) A t j
    let cutoff := physicalLevelCutoffDifference r H g (levelTransitionLo K width)
      (levelTransitionHi K width) A j
    let P := physicalLevelOperator B g V b
    let u := levelCoordinateTest (physicalLevelWeightedTest F (cutoff w))
    let force := weightedLevelTestFourier (physicalLevelWeightedTest F (cutoff (P w)))
    let comm := weightedLevelTestFourier
      (physicalLevelWeightedTest F (P (cutoff w) - cutoff (P w)))
    let μ := sourceTailMeasure a₀
    let N := scalarL2Norm (scalarTimeShiftedOperator (fun i ↦ B i ∘ levelPhysicalCoordinates)
      (fun i k ↦ g i k ∘ levelPhysicalCoordinates) (V ∘ levelPhysicalCoordinates)
      (fun a ↦ b + deriv F a) u)
    N = lpNorm (force + comm) 2 μ ∧ N ≤ lpNorm force 2 μ + lpNorm comm 2 μ := by
  intro F cutoff P u force comm μ N
  have hlo (i : ℕ) : 0 ≤ levelTransitionLo K width i :=
    (half_pos (hK i)).le.trans (levelTransition_bounds (hK i) (hwidth i)).1.le
  have hhi (i : ℕ) : levelTransitionLo K width i < levelTransitionHi K width i :=
    (levelTransition_bounds (hK i) (hwidth i)).2.1.trans
      (levelTransition_bounds (hK i) (hwidth i)).2.2.1
  obtain ⟨hwP, hwPs⟩ := physicalLevelOperator_test hB hg hV b w.property.1
  obtain ⟨hcut, hcutc, hcuts⟩ := physicalLevelCutoffDifference_test (A := A) hr hT hH hHp hg hc
    hEll hlo hhi w.property.1 w.property.2.1 w.property.2.2 j
  obtain ⟨hk, hkc, hks⟩ := physicalLevelCutoffDifference_test (A := A) hr hT hH hHp hg hc
    hEll hlo hhi hwP (w.property.2.1.of_isClosed_subset (isClosed_tsupport _) hwPs)
    (hwPs.trans w.property.2.2) j
  obtain ⟨hp, hps⟩ := physicalLevelOperator_test hB hg hV b hcut
  let f := physicalLevelWeightedTest F (cutoff (P w))
  let v := physicalLevelWeightedTest F (P (cutoff w) - cutoff (P w))
  have hweight : ContDiff ℝ ∞ (fun z : ST ↦ Real.exp (-F z.1)) :=
    (contDiff_smoothLevel γ (δ / 32) A t j).neg.exp.comp contDiff_fst
  have hf : ContDiff ℝ ∞ f := hweight.mul hk
  have hfs : tsupport f ⊆ tsupport (cutoff (P w)) := tsupport_mul_subset_right
  have hfc : HasCompactSupport f := hkc.of_isClosed_subset (isClosed_tsupport _) hfs
  have hv : ContDiff ℝ ∞ v := hweight.mul (hp.sub hk)
  have hsv : tsupport v ⊆ tsupport (P (cutoff w) - cutoff (P w)) := tsupport_mul_subset_right
  have hpvc : HasCompactSupport (P (cutoff w)) := hcutc.of_isClosed_subset (isClosed_tsupport _) hps
  have hvc : HasCompactSupport v := (hpvc.sub hkc).of_isClosed_subset (isClosed_tsupport _) hsv
  have hvs : tsupport v ⊆ T ×ˢ Metric.closedBall x₀ (R + r) :=
    hsv.trans ((tsupport_sub _ _).trans (union_subset (hps.trans hcuts) hks))
  have htime : tsupport (f + v) ⊆ Prod.fst ⁻¹' Ioi a₀ :=
    ((tsupport_add _ _).trans (union_subset (hfs.trans hks) hvs)).trans (fun _ hz ↦ hTime hz.1)
  have hsum : physicalLevelWeightedTest F (P (cutoff w)) = f + v := by
    funext z
    change Real.exp (-F z.1) * P (cutoff w) z =
      Real.exp (-F z.1) * cutoff (P w) z +
        Real.exp (-F z.1) * (P (cutoff w) z - cutoff (P w) z)
    rw [mul_sub, add_sub_cancel]
  have hsplit := scalarTimeShiftedOperator_weightedLevelCoordinateTest
    (V := V) hB hg (contDiff_smoothLevel γ (δ / 32) A t j) hcut b
  have heq : N = lpNorm (force + comm) 2 μ := by
    unfold N
    rw [hsplit, hsum]
    calc
      _ = lpNorm (weightedLevelTestFourier (f + v)) 2 μ :=
        (lpNorm_weightedLevelTestFourier_eq_scalarL2Norm
          (w := f + v) (hf.add hv) (hfc.add hvc) htime).symm
      _ = _ := by rw [weightedLevelTestFourier_add_compact hf hfc hv hvc]
  refine ⟨heq, heq.le.trans ?_⟩
  exact lpNorm_add_le (g := comm) (memLp_weightedLevelTestFourier_sourceTail hf hfc a₀)
    (by norm_num)

/-- The common start gap and the exported scale and curvature bounds give
the physical weighted-pair estimate at every level, with the same coercivity
coefficient as the half-center formulation. -/
theorem AdjointProfiles.exists_level_test_pair_coercivity_of_start_gap
    {P : ℝ} (F : AdjointProfiles 3 P)
    {δ Ωε J b γ Cbasic : ℝ} {Ω : Fin 2 → ℝ} {U : Set (Fin 3 → ℝ)}
    {η Clarge : ℕ → ℝ}
    (hδ : 0 < δ) (hF : F.EnergyBounds δ Ω Ωε J)
    (hbasic : 0 ≤ Cbasic) (hlarge : ∀ i, 0 < Clarge i)
    (frozen : ∀ i, ∀ h > 0, ∀ θ c,
      c ∈ Icc (b + γ) (b + γ + (i + 1 : ℕ) * (δ / 32)) → ∀ u : CT → ℂ,
      IsAdjointTest U u → (∀ x ∈ tsupport u, carrierScale h δ x.1 < η i) →
      adjointLargeNorm (carrierScale h δ) u ≤
        Clarge i * (scalarL2Norm (F.operator δ Ω Ωε h θ c u) +
          adjointLowNorm (carrierScale h δ) u)) :
    ∃ τ : ℕ → ℝ, (∀ i, 0 < τ i) ∧
      ∀ {h r R outer c a₀ : ℝ} {x₀ : Space} {T : Set ℝ} {K width A t : ℕ → ℝ}
        (θ : Fin 2 → AddCircle P),
      0 < h → 0 < r → R + r < outer → 0 ≤ a₀ → IsCompact T → T ⊆ Ioi a₀ →
      (∀ x : CT, (levelPhysicalCoordinates x).2 ∈ Metric.ball x₀ outer → x.2 ∈ U) →
      (∀ u : CT → ℂ, IsAdjointTest U u →
        adjointBracketNorm u + adjointTruncatedTimeNorm (carrierScale h δ) u ≤
          Cbasic * scalarL2Norm (F.operator δ Ω Ωε h θ (b + γ) u)) →
      (∀ i, 0 < K i) → (∀ i, 0 < width i) → (∀ i, 0 < A i) → (∀ i, 0 < t i) →
      (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) →
      (∀ i a, A i - Real.sqrt (A i) ≤ a → sourceScheduleScale h δ a < η i) →
      (∀ i a, A i - Real.sqrt (A i) ≤ a →
        |deriv (deriv (smoothLevel γ (δ / 32) A t (i + 1))) a| < τ i) →
      0 < c →
      (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤
        ∑ k, ∑ l, F.b δ Ω Ωε h θ k l (levelPhysicalCoordinates.symm z) * ξ k * ξ l) →
      (ContDiff ℝ ∞ (fun z : ST ↦
        (carrierScale h δ (levelPhysicalCoordinates.symm z).1)⁻¹ ^ 2 *
          F.V₀ δ h (levelPhysicalCoordinates.symm z).1 +
          F.W₀ δ Ω Ωε h θ (levelPhysicalCoordinates.symm z))) →
      ∀ (w : weightedLevelCompactTests (T ×ˢ Metric.closedBall x₀ R)) (j : ℕ),
      let H := sourceScheduleScale h δ
      let B := fun k ↦ F.B δ Ω Ωε h θ k ∘ levelPhysicalCoordinates.symm
      let g := fun k l ↦ F.b δ Ω Ωε h θ k l ∘ levelPhysicalCoordinates.symm
      let V := fun z : ST ↦ (carrierScale h δ (levelPhysicalCoordinates.symm z).1)⁻¹ ^ 2 *
        F.V₀ δ h (levelPhysicalCoordinates.symm z).1 +
        F.W₀ δ Ω Ωε h θ (levelPhysicalCoordinates.symm z)
      let f := smoothLevel γ (δ / 32) A t j
      let cutoff := physicalLevelCutoffDifference r H g (levelTransitionLo K width)
        (levelTransitionHi K width) A j
      let u := levelCoordinateTest (physicalLevelWeightedTest f (cutoff w))
      let q := physicalLevelTestPairs H A
        (levelPhysicalCutoffKernels r H g (levelTransitionLo K width)
          (levelTransitionHi K width)) w
      let Q := fun z : ST ↦ Real.exp (-f z.1) • (q j z.1 z.2 - q (j + 1) z.1 z.2)
      let adj := physicalLevelOperator B g V b
      let force := weightedLevelTestFourier (physicalLevelWeightedTest f (cutoff (adj w)))
      let comm := weightedLevelTestFourier
        (physicalLevelWeightedTest f (adj (cutoff w) - cutoff (adj w)))
      let μ := sourceTailMeasure a₀
      lpNorm (fun z ↦ (Q z).fst) 2 μ + lpNorm (fun z ↦ (Q z).snd) 2 μ ≤
        levelTestCoercivityConstant Cbasic Clarge γ δ j *
          (lpNorm force 2 μ + lpNorm comm 2 μ +
            if j = 0 then 0 else adjointLowNorm H u) := by
  choose τ hτ hestimate using fun i ↦ F.level_succ_large_coercivity_of_start_gap
    U i hδ hF (hlarge i) (frozen i)
  refine ⟨τ, hτ, ?_⟩
  intro h r R outer c a₀ x₀ T K width A t θ hh hr hmargin ha₀ hT hTime hball
    basic hK hwid hA ht hgap hscale hcurv hc hEll hV w j H B g V f cutoff u q Q adj force comm μ
  have hV' : ContDiff ℝ ∞ V := hV
  have hball' (x : CT) (hx : (levelPhysicalCoordinates x).2 ∈ Metric.closedBall x₀ (R + r)) :
      x.2 ∈ U := hball x (Metric.closedBall_subset_ball hmargin hx)
  have hTime' : T ⊆ Ioi 0 := fun a ha ↦ ha₀.trans_lt (hTime ha)
  have hH : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHp (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hB (i : Fin 3) : ContDiff ℝ ∞ (B i) :=
    (hF.smooth_drift h hh θ i).comp levelPhysicalCoordinates.symm.contDiff
  have hg (i k : Fin 3) : ContDiff ℝ ∞ (g i k) :=
    (hF.smooth_metric h hh θ i k).comp levelPhysicalCoordinates.symm.contDiff
  obtain ⟨hpair, hpairLarge⟩ := physicalLevelTransition_testPairs_norm_le
    (γ := γ) (δ := δ) (A := A) (t := t) hr hT hTime hH hHp hg hc hEll hK hwid hδ.le w j
  have hforce : scalarL2Norm (F.variableOperator δ Ω Ωε h θ (fun a ↦ b + deriv f a) u) ≤
      lpNorm force 2 μ + lpNorm comm 2 μ := by
    have hnorm := (physicalLevelTransition_adjoint_forcing_norm_of_support
      (γ := γ) (δ := δ) (b := b) (A := A) (t := t)
      hr hT hTime hH hHp hB hg hV' hc hEll hK hwid w j).2
    have hBe : (fun i ↦ B i ∘ levelPhysicalCoordinates) = F.B δ Ω Ωε h θ := by
      funext i x
      simp only [B, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
    have hge : (fun i k ↦ g i k ∘ levelPhysicalCoordinates) = F.b δ Ω Ωε h θ := by
      funext i k x
      simp only [g, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
    have hVe : V ∘ levelPhysicalCoordinates = fun x : CT ↦
        (carrierScale h δ x.1)⁻¹ ^ 2 * F.V₀ δ h x.1 + F.W₀ δ Ω Ωε h θ x := by
      funext x
      simp only [V, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
    change scalarL2Norm (scalarTimeShiftedOperator (fun i ↦ B i ∘ levelPhysicalCoordinates)
      (fun i k ↦ g i k ∘ levelPhysicalCoordinates) (V ∘ levelPhysicalCoordinates)
      (fun a ↦ b + deriv f a) u) ≤ _ at hnorm
    rw [hBe, hge, hVe] at hnorm
    exact hnorm
  have hfactor : 0 ≤ 1 + (|γ| + j * (δ / 32)) := by positivity
  cases j with
  | zero =>
    have hest := F.level_zero_basic_coercivity (A := A) (t := t) (δ := δ)
      hF hh basic hr hT hTime' hball' hK hwid hc hEll w.property.1 w.property.2.1 w.property.2.2
    refine hpair.trans (mul_le_mul_of_nonneg_left
      (hest.trans (mul_le_mul_of_nonneg_left hforce hbasic)) hfactor |>.trans_eq ?_)
    simp only [levelTestCoercivityConstant, ite_true, add_zero, mul_assoc]
  | succ i =>
    have hest := hestimate i θ hh hr hT hTime' hball' hK hwid hA ht hgap (hscale i)
      (hcurv i) hc hEll w.property.1 w.property.2.1 w.property.2.2
    refine hpairLarge.trans (mul_le_mul_of_nonneg_left
      (hest.trans (mul_le_mul_of_nonneg_left (add_le_add hforce le_rfl)
        (mul_nonneg (by norm_num) (hlarge i).le))) hfactor |>.trans_eq ?_)
    simp only [levelTestCoercivityConstant, Nat.succ_ne_zero, ite_false,
      Nat.succ_sub_one, mul_assoc]
    rfl

end NLW

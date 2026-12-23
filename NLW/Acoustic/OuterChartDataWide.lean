module

public import NLW.Acoustic.OuterChartDataField
public import NLW.Acoustic.OuterChartDataSegment

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The leading primitives up to the matching radius

Section 4.1, after (4.6): the outgoing profiles extend a fixed short distance above `κ = 1`. For the
finitely many directions of the angular construction the branch of the roots contains a common
interval `[-1, 1 + δ]`, with `δ > 0`. This file also gives the derivative bounds for functions of
the radius, linear maps and the transported phases on these wider domains.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

variable {P : Type*} {n N Λ : ℕ} {ε : P → ℝ} {δ : ℝ}

/-- For the finitely many directions the branch of the roots contains a common
interval beyond `κ = 1`. -/
theorem exists_outerChartWide (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ a : AngularIndex N, Icc (-1 : ℝ) (1 + δ) ⊆ outerChartBranch (angularTemporal N a)
      (planarNormSq (angularWaveVector N Λ a)) := by
  have h (a : AngularIndex N) : ∀ᶠ t in 𝓝 (1 : ℝ), t ∈ outerChartBranch (angularTemporal N a)
      (planarNormSq (angularWaveVector N Λ a)) :=
    (isOpen_outerChartBranch _ _).mem_nhds
      (mem_outerChartBranch (outerChartAngular_pos hN hΛ a).2.le le_rfl)
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_all.mpr h)
  refine ⟨r / 2, half_pos hr, fun a t ht ↦ ?_⟩
  rcases le_or_gt t 1 with h₁ | h₁
  · exact mem_outerChartBranch (outerChartAngular_pos hN hΛ a).2.le h₁
  · refine hb t ?_ a
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr h₁)]
    linarith [ht.2]

/-- The scaled radii with physical radius in `(-1, 1 + δ)`. -/
@[expose] def outerChartWideDomain (δ ε : ℝ) : Set OutgoingJetPoint :=
  {x | 1 + ε * x.1 ∈ Ioo (-1 : ℝ) (1 + δ)}

theorem isOpen_outerChartWideDomain (δ ε : ℝ) : IsOpen (outerChartWideDomain δ ε) :=
  isOpen_Ioo.preimage (by fun_prop)

theorem convex_outerChartWideDomain (δ ε : ℝ) : Convex ℝ (outerChartWideDomain δ ε) := by
  intro x hx y hy s t hs ht hst
  have h := convex_Ioo (-1 : ℝ) (1 + δ) hx hy hs ht hst
  change 1 + ε * (s * x.1 + t * y.1) ∈ Ioo (-1 : ℝ) (1 + δ)
  have he : s • (1 + ε * x.1) + t • (1 + ε * y.1) = 1 + ε * (s * x.1 + t * y.1) := by
    simp only [smul_eq_mul]
    linear_combination hst
  rwa [he] at h

/-- A family with uniformly bounded derivatives on the wide domains. -/
abbrev OuterChartWideBounded (δ : ℝ) (n : ℕ) (ε : P → ℝ) (g : P → OutgoingJetPoint → ℝ) : Prop :=
  OuterChartJetBounded n (fun i ↦ outerChartWideDomain δ (ε i))
    (fun i ↦ outerChartWideDomain δ (ε i)) g

section Maps

variable (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1)
include hε

private theorem radius_slope : OuterChartJetSlope n (fun i ↦ outerChartWideDomain δ (ε i))
    (fun i ↦ outerChartWideDomain δ (ε i)) fun i (x : OutgoingJetPoint) ↦ 1 + ε i * x.1 := by
  have h₁ : OuterChartJetSlope n (fun i ↦ outerChartWideDomain δ (ε i))
      (fun i ↦ outerChartWideDomain δ (ε i))
      fun i x ↦ (ε i • ContinuousLinearMap.fst ℝ ℝ ((ℝ × ℝ) × (ℝ × ℝ))) x :=
    OuterChartJetSlope.linear (fun i ↦ _) (C := ‖ContinuousLinearMap.fst ℝ ℝ ((ℝ × ℝ) × (ℝ × ℝ))‖)
      fun i ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hε i).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hε i).2
  exact (OuterChartJetSlope.const fun _ ↦ (1 : ℝ)).add h₁
    (fun _ ↦ isOpen_outerChartWideDomain _ _) fun _ ↦ subset_rfl

/-- A smooth map of the radius on the wide domains. -/
theorem outerChartWide_radial_slope {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : Set ℝ}
    (hV : IsOpen V) (hKV : Icc (-1 : ℝ) (1 + δ) ⊆ V) {g : ℝ → F} (hg : ContDiffOn ℝ ∞ g V) :
    OuterChartJetSlope n (fun i ↦ outerChartWideDomain δ (ε i))
      (fun i ↦ outerChartWideDomain δ (ε i)) fun i x ↦ g (1 + ε i * x.1) :=
  (OuterChartJetSlope.of_compact hV isCompact_Icc hKV hg n).comp (radius_slope hε) (fun _ ↦ hV)
    (fun _ ↦ hKV) (fun _ ↦ isOpen_outerChartWideDomain _ _) (fun _ ↦ subset_rfl)
    (fun _ _ hp ↦ hKV (Ioo_subset_Icc_self hp)) fun _ _ hp ↦ Ioo_subset_Icc_self hp

private theorem radial_bounded {V : Set ℝ} (hV : IsOpen V) (hKV : Icc (-1 : ℝ) (1 + δ) ⊆ V)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g V) :
    OuterChartWideBounded δ n ε fun i x ↦ g (1 + ε i * x.1) :=
  (OuterChartJetBounded.of_compact hV isCompact_Icc hKV hg n).comp_slope (radius_slope hε)
    (fun _ ↦ hV) (fun _ ↦ hKV) (fun _ ↦ isOpen_outerChartWideDomain _ _) (fun _ ↦ subset_rfl)
    (fun _ _ hp ↦ hKV (Ioo_subset_Icc_self hp)) fun _ _ hp ↦ Ioo_subset_Icc_self hp

omit hε in
/-- A fixed bounded linear map on the wide domains. -/
theorem outerChartWide_linear_slope {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : OutgoingJetPoint →L[ℝ] F) : OuterChartJetSlope n (fun i ↦ outerChartWideDomain δ (ε i))
      (fun i ↦ outerChartWideDomain δ (ε i)) fun (_ : P) x ↦ L x :=
  OuterChartJetSlope.linear (fun _ ↦ L) fun _ ↦ le_rfl

private noncomputable def phaseLinear (N : ℕ) (a : AngularIndex N) : OutgoingJetPoint →L[ℝ] ℝ :=
  ((angularLabel N a).1 : ℝ) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ _))) +
  ((angularLabel N a).2 : ℝ) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ _)))

/-- The transported phases on the wide domains. -/
theorem outerChartWide_phase_slope (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (a : AngularIndex N)
    (hb : Icc (-1 : ℝ) (1 + δ) ⊆ outerChartBranch (angularTemporal N a)
      (planarNormSq (angularWaveVector N Λ a))) :
    OuterChartJetSlope n (fun i ↦ outerChartWideDomain δ (ε i)) (fun i ↦ outerChartWideDomain δ (ε i))
      fun i (x : OutgoingJetPoint) ↦ outgoingAngularPhase N Λ (ε i) a (1 + ε i * x.1) x.2.2 := by
  obtain ⟨hn, hk⟩ := outerChartAngular_pos hN hΛ a
  have ho (i : P) := isOpen_outerChartWideDomain δ (ε i)
  have hs (i : P) : outerChartWideDomain δ (ε i) ⊆ outerChartWideDomain δ (ε i) := subset_rfl
  let fst : OutgoingJetPoint →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ((ℝ × ℝ) × (ℝ × ℝ))
  let I : ℝ → ℝ := fun u ↦ ∫ t in (1 : ℝ)..u, outgoingAngularRoot N Λ a t
  have hroot : OuterChartWideBounded δ n ε fun i x ↦ outgoingAngularRoot N Λ a (1 + ε i * x.1) :=
    radial_bounded hε (isOpen_outerChartBranch _ _) hb (contDiffOn_outerChartRoot hn)
  have hI (i : P) : ContDiffOn ℝ ∞ (fun x : OutgoingJetPoint ↦ I (1 + ε i * x.1) / ε i)
      (outerChartWideDomain δ (ε i)) := by
    refine ContDiffOn.div_const ?_ _
    exact (contDiffOn_outerChartPhase hn hk.le).comp (contDiff_const.add
      (contDiff_const.mul contDiff_fst)).contDiffOn fun x hx ↦ hb (Ioo_subset_Icc_self hx)
  have h₁ : OuterChartJetSlope n (fun i ↦ outerChartWideDomain δ (ε i))
      (fun i ↦ outerChartWideDomain δ (ε i))
      fun i (x : OutgoingJetPoint) ↦ I (1 + ε i * x.1) / ε i := by
    refine OuterChartJetSlope.of_fderiv ho hs hI hroot (fun _ ↦ fst) (fun _ ↦ le_rfl) fun i x hx ↦ ?_
    have hr : HasFDerivAt (fun x : OutgoingJetPoint ↦ 1 + ε i * x.1) (ε i • fst) x :=
      (fst.hasFDerivAt.const_mul (ε i)).const_add 1
    have hd : HasDerivAt I (outgoingAngularRoot N Λ a (1 + ε i * x.1)) (1 + ε i * x.1) := by
      have h := hasDerivAt_outgoingAngularPhase N Λ 1 (1 + ε i * x.1) a (0, 0)
      have h' := h.const_sub (angularPhase (angularLabel N a) (angularOffset N a) (0, 0))
      rw [neg_neg, div_one] at h'
      refine h'.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
      simp [outgoingAngularPhase, I]
    have h := (hd.comp_hasFDerivAt x hr).mul_const (ε i)⁻¹
    refine HasFDerivAt.fderiv (h.congr_fderiv ?_)
    rw [smul_smul, smul_smul]
    congr 1
    field_simp [(hε i).1.ne']
  have h₃ := (((outerChartWide_linear_slope (n := n) (δ := δ) (ε := ε) (phaseLinear N a)).add
    (OuterChartJetSlope.const fun _ ↦ angularOffset N a) ho hs).add
    (h₁.clm ho hs (fun _ ↦ -ContinuousLinearMap.id ℝ ℝ) fun _ ↦ le_rfl) ho hs)
  exact h₃.congr ho hs fun i x _ ↦ sub_eq_add_neg _ _

end Maps

end NLW

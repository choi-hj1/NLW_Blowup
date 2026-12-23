module

public import NLW.Acoustic.OuterChartDataPairOps

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The profiles in the scaled radius

Section 4.3, the proof of Lemma 4.5: for `N ≥ 2457600`, `Λ ≥ 4` and `0 < ε ≤ 1`, the transported
phases have derivatives of positive order, in the radius measured in units of `ε`, in the slow
position and in the angles, bounded uniformly in `ε`, although the phases are unbounded. Hence a
pair profile with bounded derivatives, evaluated at these phases, has bounded derivatives.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

variable {P : Type*} {n N Λ : ℕ} {ε : P → ℝ}

/-- The points of scaled radius `x` with physical radius `1 + ε x` in `(-1, 1)`. -/
@[expose] def outerChartJetDomain (ε : ℝ) : Set OutgoingJetPoint := {x | 1 + ε * x.1 ∈ Ioo (-1 : ℝ) 1}

theorem isOpen_outerChartJetDomain (ε : ℝ) : IsOpen (outerChartJetDomain ε) :=
  isOpen_Ioo.preimage (by fun_prop)

theorem outerChartJetDomain_subset (ε : ℝ) : outerChartJetDomain ε ⊆ outgoingJetDomain ε 1 := fun _ hx ↦ hx.2

/-- A map with bounded first derivative and its higher derivatives. -/
theorem OuterChartJetSlope.of_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {V K : P → Set E} (hV : ∀ i, IsOpen (V i))
    (hKV : ∀ i, K i ⊆ V i) {h : P → E → F} (hh : ∀ i, ContDiffOn ℝ ∞ (h i) (V i))
    {c : P → E → ℝ} (hc : OuterChartJetBounded n V K c) (l : P → E →L[ℝ] F) {D : ℝ} (hl : ∀ i, ‖l i‖ ≤ D)
    (hd : ∀ i, ∀ e ∈ V i, fderiv ℝ (h i) e = c i e • l i) : OuterChartJetSlope n V K h := by
  obtain ⟨C, hC⟩ := hc.2
  refine ⟨hh, D * C, fun m h₁ hm i e he ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h₁
  rw [← norm_iteratedFDeriv_fderiv]
  let L : ℝ →L[ℝ] (E →L[ℝ] F) := ContinuousLinearMap.toSpanSingleton ℝ (l i)
  have hL : ‖L‖ ≤ D := by
    rw [ContinuousLinearMap.norm_toSpanSingleton]
    exact hl i
  have h₂ : fderiv ℝ (h i) =ᶠ[𝓝 e] fun e ↦ L (c i e) := by
    filter_upwards [(hV i).mem_nhds (hKV i he)] with q hq
    rw [hd i q hq]
    rfl
  rw [(h₂.iteratedFDeriv ℝ m).eq_of_nhds]
  have h₃ := L.norm_iteratedFDeriv_comp_left (((hc.1 i).contDiffAt
    ((hV i).mem_nhds (hKV i he))).of_le (show (m : ℕ∞ω) ≤ ∞ by simp)) le_rfl
  exact h₃.trans (mul_le_mul hL (hC m (by omega) i e he) (norm_nonneg _)
    ((norm_nonneg L).trans hL))

/-- A family on the scaled domains with uniformly bounded derivatives. -/
abbrev OuterChartScaledBounded (n : ℕ) (ε : P → ℝ) (g : P → OutgoingJetPoint → ℝ) : Prop :=
  OuterChartJetBounded n (fun i ↦ outerChartJetDomain (ε i)) (fun i ↦ outerChartJetDomain (ε i)) g

namespace OuterChartScaledBounded

variable {f g : P → OutgoingJetPoint → ℝ}

theorem add' (hf : OuterChartScaledBounded n ε f) (hg : OuterChartScaledBounded n ε g) :
    OuterChartScaledBounded n ε fun i p ↦ f i p + g i p :=
  hf.add hg (fun _ ↦ isOpen_outerChartJetDomain _) fun _ ↦ subset_rfl

theorem mul' (hf : OuterChartScaledBounded n ε f) (hg : OuterChartScaledBounded n ε g) :
    OuterChartScaledBounded n ε fun i p ↦ f i p * g i p :=
  hf.mul hg (fun _ ↦ isOpen_outerChartJetDomain _) fun _ ↦ subset_rfl

theorem const' {c : P → ℝ} {C : ℝ} (hc : ∀ i, |c i| ≤ C) : OuterChartScaledBounded n ε fun i _ ↦ c i :=
  OuterChartJetBounded.const hc

theorem const_mul' (hg : OuterChartScaledBounded n ε g) {c : P → ℝ} {C : ℝ} (hc : ∀ i, |c i| ≤ C) :
    OuterChartScaledBounded n ε fun i p ↦ c i * g i p := (const' hc).mul' hg

theorem congr' (hg : OuterChartScaledBounded n ε g) (h : ∀ i, EqOn (f i) (g i) (outerChartJetDomain (ε i))) :
    OuterChartScaledBounded n ε f :=
  hg.congr (fun _ ↦ isOpen_outerChartJetDomain _) (fun _ ↦ subset_rfl) h

theorem sum' {κ : Type*} (s : Finset κ) {F : κ → P → OutgoingJetPoint → ℝ}
    (hF : ∀ k ∈ s, OuterChartScaledBounded n ε (F k)) : OuterChartScaledBounded n ε fun i p ↦ ∑ k ∈ s, F k i p :=
  OuterChartJetBounded.sum s hF (fun _ ↦ isOpen_outerChartJetDomain _) fun _ ↦ subset_rfl

/-- A derivative in a bounded family of flat directions. -/
theorem dir (hg : OuterChartScaledBounded (n + 1) ε g) (b : P → OutgoingJetPoint) {D : ℝ}
    (hb : ∀ i, ‖b i‖ ≤ D) : OuterChartScaledBounded n ε fun i ↦ outgoingFlatD (b i) (g i) :=
  hg.slope.directional (fun _ ↦ isOpen_outerChartJetDomain _) (fun _ ↦ subset_rfl) b hb

theorem contDiffAt (hg : OuterChartScaledBounded n ε g) (i : P) {x : OutgoingJetPoint}
    (hx : x ∈ outerChartJetDomain (ε i)) : ContDiffAt ℝ ∞ (g i) x :=
  (hg.1 i).contDiffAt ((isOpen_outerChartJetDomain _).mem_nhds hx)

end OuterChartScaledBounded

/-- The physical radius in scaled coordinates. -/
private theorem radius_slope (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1) :
    OuterChartJetSlope n (fun i ↦ outerChartJetDomain (ε i)) (fun i ↦ outerChartJetDomain (ε i))
      fun i (x : OutgoingJetPoint) ↦ 1 + ε i * x.1 := by
  have h₁ : OuterChartJetSlope n (fun i ↦ outerChartJetDomain (ε i)) (fun i ↦ outerChartJetDomain (ε i))
      fun i x ↦ (ε i • ContinuousLinearMap.fst ℝ ℝ ((ℝ × ℝ) × (ℝ × ℝ))) x :=
    OuterChartJetSlope.linear (fun i ↦ _) (C := ‖ContinuousLinearMap.fst ℝ ℝ ((ℝ × ℝ) × (ℝ × ℝ))‖)
      fun i ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hε i).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hε i).2
  exact (OuterChartJetSlope.const fun _ ↦ (1 : ℝ)).add h₁ (fun _ ↦ isOpen_outerChartJetDomain _)
    fun _ ↦ subset_rfl

/-- A function of the radius which is smooth near `-1 ≤ κ ≤ 1`, in the scaled
coordinates. -/
theorem outerChartScaledBounded_radial (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1) {V : Set ℝ} (hV : IsOpen V)
    (hKV : Icc (-1 : ℝ) 1 ⊆ V) {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g V) :
    OuterChartScaledBounded n ε fun i x ↦ g (1 + ε i * x.1) :=
  (OuterChartJetBounded.of_compact hV isCompact_Icc hKV hg n).comp_slope (radius_slope hε) (fun _ ↦ hV)
    (fun _ ↦ hKV) (fun _ ↦ isOpen_outerChartJetDomain _) (fun _ ↦ subset_rfl)
    (fun _ _ hp ↦ hKV (Ioo_subset_Icc_self hp)) fun _ _ hp ↦ Ioo_subset_Icc_self hp

private noncomputable def phaseLinear (N : ℕ) (a : AngularIndex N) : OutgoingJetPoint →L[ℝ] ℝ :=
  ((angularLabel N a).1 : ℝ) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ _))) +
  ((angularLabel N a).2 : ℝ) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ _)))

/-- The transported phases have bounded derivatives of positive order in the
scaled coordinates. -/
theorem jetSlope_outerChartPhase (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1)
    (a : AngularIndex N) :
    OuterChartJetSlope n (fun i ↦ outerChartJetDomain (ε i)) (fun i ↦ outerChartJetDomain (ε i))
      fun i (x : OutgoingJetPoint) ↦ outgoingAngularPhase N Λ (ε i) a (1 + ε i * x.1) x.2.2 := by
  obtain ⟨hn, hk⟩ := outerChartAngular_pos hN hΛ a
  have ho (i : P) := isOpen_outerChartJetDomain (ε i)
  have hs (i : P) : outerChartJetDomain (ε i) ⊆ outerChartJetDomain (ε i) := subset_rfl
  have hb : Icc (-1 : ℝ) 1 ⊆ outerChartBranch (angularTemporal N a)
      (planarNormSq (angularWaveVector N Λ a)) := fun t ht ↦ mem_outerChartBranch hk.le ht.2
  let fst : OutgoingJetPoint →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ((ℝ × ℝ) × (ℝ × ℝ))
  let I : ℝ → ℝ := fun u ↦ ∫ t in (1 : ℝ)..u, outgoingAngularRoot N Λ a t
  have hroot : OuterChartScaledBounded n ε fun i x ↦ outgoingAngularRoot N Λ a (1 + ε i * x.1) :=
    outerChartScaledBounded_radial hε (isOpen_outerChartBranch _ _) hb (contDiffOn_outerChartRoot hn)
  have hr (i : P) (x : OutgoingJetPoint) :
      HasFDerivAt (fun x : OutgoingJetPoint ↦ 1 + ε i * x.1) (ε i • fst) x :=
    (fst.hasFDerivAt.const_mul (ε i)).const_add 1
  have hI (i : P) : ContDiffOn ℝ ∞ (fun x : OutgoingJetPoint ↦ I (1 + ε i * x.1) / ε i)
      (outerChartJetDomain (ε i)) := by
    refine ContDiffOn.div_const ?_ _
    exact (contDiffOn_outerChartPhase hn hk.le).comp (contDiff_const.add
      (contDiff_const.mul contDiff_fst)).contDiffOn fun x hx ↦ hb (Ioo_subset_Icc_self hx)
  have h₁ : OuterChartJetSlope n (fun i ↦ outerChartJetDomain (ε i)) (fun i ↦ outerChartJetDomain (ε i))
      fun i (x : OutgoingJetPoint) ↦ I (1 + ε i * x.1) / ε i := by
    refine OuterChartJetSlope.of_fderiv ho hs hI hroot (fun _ ↦ fst) (fun _ ↦ le_rfl) fun i x hx ↦ ?_
    have hd : HasDerivAt I (outgoingAngularRoot N Λ a (1 + ε i * x.1)) (1 + ε i * x.1) := by
      have h := hasDerivAt_outgoingAngularPhase N Λ 1 (1 + ε i * x.1) a (0, 0)
      have h' := h.const_sub (angularPhase (angularLabel N a) (angularOffset N a) (0, 0))
      rw [neg_neg, div_one] at h'
      refine h'.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
      simp [outgoingAngularPhase, I]
    have h := (hd.comp_hasFDerivAt x (hr i x)).mul_const (ε i)⁻¹
    refine HasFDerivAt.fderiv ?_
    refine h.congr_fderiv ?_
    rw [smul_smul, smul_smul]
    congr 1
    field_simp [(hε i).1.ne']
  have h₂ : OuterChartJetSlope n (fun i ↦ outerChartJetDomain (ε i)) (fun i ↦ outerChartJetDomain (ε i))
      fun (_ : P) x ↦ phaseLinear N a x := OuterChartJetSlope.linear (fun _ ↦ _) fun _ ↦ le_rfl
  have h₃ := (h₂.add (OuterChartJetSlope.const fun _ ↦ angularOffset N a) ho hs).add
    (h₁.clm ho hs (fun _ ↦ -ContinuousLinearMap.id ℝ ℝ) fun _ ↦ le_rfl) ho hs
  refine h₃.congr ho hs fun i x _ ↦ ?_
  exact sub_eq_add_neg _ _

/-- The chart map of a pair of waves has bounded derivatives. -/
theorem jetSlope_outerChartPairChart (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1)
    (a b : AngularIndex N) :
    OuterChartJetSlope n (fun i ↦ outerChartJetDomain (ε i)) (fun i ↦ outerChartJetDomain (ε i))
      fun i ↦ outgoingPairChart N Λ (ε i) 1 a b := by
  have ho (i : P) := isOpen_outerChartJetDomain (ε i)
  have hs (i : P) : outerChartJetDomain (ε i) ⊆ outerChartJetDomain (ε i) := subset_rfl
  have h₁ : OuterChartJetSlope n (fun i ↦ outerChartJetDomain (ε i)) (fun i ↦ outerChartJetDomain (ε i))
      fun (_ : P) x ↦ ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ ((ℝ × ℝ) × (ℝ × ℝ)))) x :=
    OuterChartJetSlope.linear (fun _ ↦ _) fun _ ↦ le_rfl
  exact (radius_slope hε).prodMk (h₁.prodMk ((jetSlope_outerChartPhase hN hΛ hε a).prodMk
    (jetSlope_outerChartPhase hN hΛ hε b) ho hs) ho hs) ho hs

/-- Evaluation of a bounded pair family at the transported phases. -/
theorem OuterChartPairBounded.on_chart {g : P → OutgoingPairPoint → ℝ} (hg : OuterChartPairBounded n g)
    (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1) (a b : AngularIndex N) :
    OuterChartScaledBounded n ε fun i x ↦ g i (outgoingPairChart N Λ (ε i) 1 a b x) :=
  hg.comp_slope (jetSlope_outerChartPairChart hN hΛ hε a b) (fun _ ↦ isOpen_outerChartPairDomain)
    (fun _ ↦ subset_rfl) (fun _ ↦ isOpen_outerChartJetDomain _) (fun _ ↦ subset_rfl)
    (fun _ _ hx ↦ hx) fun _ _ hx ↦ hx

end NLW

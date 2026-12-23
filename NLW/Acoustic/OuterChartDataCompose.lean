module

public import NLW.Acoustic.OuterChartDataBounded

import NLW.Acoustic.OuterChartDataJet
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Composition with families of bounded scaled derivatives

Section 4.4, after (4.20): the outgoing profiles are smooth functions of the radius, the slow
position and rapidly varying phases. A smooth function with bounded derivatives, evaluated at
functions whose derivatives in `ε ∂_s` and `∂` are bounded, stays in the class. The phases
themselves may be unbounded.
-/

public section

namespace NLW

open Set
open scoped BigOperators Topology ContDiff

variable {P : Type*} {n : ℕ} {ε : P → ℝ} {Ω : P → Set OuterChartPoint}

/-- A family of smooth functions whose scaled derivatives of orders one through
`n` have a common bound on the regions. The functions need not be bounded. -/
@[expose] def OuterChartSlope (n : ℕ) (ε : P → ℝ) (Ω : P → Set OuterChartPoint)
    (f : P → OuterChartPoint → ℝ) : Prop :=
  (∀ i, ContDiff ℝ ∞ (f i)) ∧ ∃ C, ∀ w : List (Option BootLetter), w ≠ [] → w.length ≤ n →
    ∀ i, ∀ z ∈ Ω i, |outerChartWord (outerScaledLetter (ε i)) w (f i) z| ≤ C

theorem OuterBounded.slope {f : P → OuterChartPoint → ℝ} (hf : OuterBounded n ε Ω f) :
    OuterChartSlope n ε Ω f := ⟨hf.1, hf.2.imp fun _ h w _ ↦ h w⟩

namespace OuterChartSlope

variable {f g : P → OuterChartPoint → ℝ}

theorem mono {k : ℕ} (hf : OuterChartSlope n ε Ω f) (h : k ≤ n) : OuterChartSlope k ε Ω f :=
  ⟨hf.1, hf.2.imp fun _ hC w hw hk ↦ hC w hw (hk.trans h)⟩

/-- Each scaled derivative of a member of the class is bounded with its derivatives. -/
theorem letter (hf : OuterChartSlope (n + 1) ε Ω f) (c : Option BootLetter) :
    OuterBounded n ε Ω fun i ↦ inwardTraceDirectional (outerScaledLetter (ε i) c) (f i) := by
  obtain ⟨C, hC⟩ := hf.2
  refine ⟨fun i ↦ contDiff_inwardTraceDirectional (hf.1 i) _, C, fun w hw i z hz ↦ ?_⟩
  rw [outerChartWord_directional (hf.1 i)]
  exact hC (c :: w) (List.cons_ne_nil _ _) (by simpa using hw) i z hz

/-- Boundedness of all first scaled derivatives gives membership. -/
theorem of_letters (hs : ∀ i, ContDiff ℝ ∞ (f i))
    (h : ∀ c, OuterBounded n ε Ω fun i ↦
      inwardTraceDirectional (outerScaledLetter (ε i) c) (f i)) : OuterChartSlope (n + 1) ε Ω f := by
  choose C hC using fun c ↦ (h c).2
  refine ⟨hs, ∑ c, |C c|, fun w hw hl i z hz ↦ ?_⟩
  obtain ⟨c, w, rfl⟩ := List.exists_cons_of_ne_nil hw
  rw [outerChartWord_cons, ← outerChartWord_directional (hs i)]
  exact ((hC c w (by simpa using hl) i z hz).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun c ↦ |C c|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ c))

theorem bounded (hf : OuterChartSlope n ε Ω f) {C : ℝ} (hC : ∀ i, ∀ z ∈ Ω i, |f i z| ≤ C) :
    OuterBounded n ε Ω f := by
  obtain ⟨D, hD⟩ := hf.2
  refine ⟨hf.1, max C D, fun w hw i z hz ↦ ?_⟩
  rcases eq_or_ne w [] with rfl | h
  · exact (hC i z hz).trans (le_max_left _ _)
  · exact (hD w h hw i z hz).trans (le_max_right _ _)

theorem add (hf : OuterChartSlope n ε Ω f) (hg : OuterChartSlope n ε Ω g) :
    OuterChartSlope n ε Ω fun i z ↦ f i z + g i z := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  refine ⟨fun i ↦ (hf.1 i).add (hg.1 i), C + D, fun w hw hl i z hz ↦ ?_⟩
  rw [outerChartWord_add (hf.1 i) (hg.1 i)]
  exact (abs_add_le _ _).trans (add_le_add (hC w hw hl i z hz) (hD w hw hl i z hz))

end OuterChartSlope

section Compose

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A family of functions, smooth on the open sets `V i`, whose derivatives
through order `n` have a common bound on the sets `K i`. -/
@[expose] def OuterChartJetBounded (n : ℕ) (V K : P → Set E) (g : P → E → ℝ) : Prop :=
  (∀ i, ContDiffOn ℝ ∞ (g i) (V i)) ∧
    ∃ C, ∀ m ≤ n, ∀ i, ∀ e ∈ K i, ‖iteratedFDeriv ℝ m (g i) e‖ ≤ C

namespace OuterChartJetBounded

variable {V K : P → Set E} {g : P → E → ℝ}

theorem mono {k : ℕ} (hg : OuterChartJetBounded n V K g) (h : k ≤ n) : OuterChartJetBounded k V K g :=
  ⟨hg.1, hg.2.imp fun _ hC m hm ↦ hC m (hm.trans h)⟩

/-- One smooth function has bounded derivatives on a compact set. -/
theorem of_compact {V K : Set E} (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V) {g : E → ℝ}
    (hg : ContDiffOn ℝ ∞ g V) (n : ℕ) :
    OuterChartJetBounded n (fun _ : P ↦ V) (fun _ ↦ K) fun _ ↦ g := by
  have h (m : ℕ) : ∃ C, ∀ e ∈ K, ‖iteratedFDeriv ℝ m g e‖ ≤ C := by
    refine hK.exists_bound_of_continuousOn fun e he ↦ ?_
    exact (((hg.contDiffAt (hV.mem_nhds (hKV he))).differentiableAt_iteratedFDeriv
      (by exact_mod_cast WithTop.coe_lt_top m)).continuousAt).continuousWithinAt
  choose C hC using h
  refine ⟨fun _ ↦ hg, ∑ m ∈ Finset.range (n + 1), |C m|, fun m hm _ e he ↦ ?_⟩
  exact ((hC m e he).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun m ↦ |C m|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))

/-- A derivative in a fixed direction costs one order. -/
theorem directional (hV : ∀ i, IsOpen (V i)) (hKV : ∀ i, K i ⊆ V i)
    (hg : OuterChartJetBounded (n + 1) V K g) (b : E) :
    OuterChartJetBounded n V K fun i e ↦ fderiv ℝ (g i) e b := by
  obtain ⟨C, hC⟩ := hg.2
  have hd (i : P) : ContDiffOn ℝ ∞ (fderiv ℝ (g i)) (V i) :=
    (hg.1 i).fderiv_of_isOpen (hV i) (by simp)
  let L : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ b
  have hL : ‖L‖ ≤ ‖b‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg b) fun T ↦ by
    rw [mul_comm]
    exact T.le_opNorm b
  refine ⟨fun i ↦ L.contDiff.comp_contDiffOn (hd i), ‖b‖ * C, fun m hm i e he ↦ ?_⟩
  have hat : ContDiffAt ℝ ∞ (fderiv ℝ (g i)) e :=
    (hd i).contDiffAt ((hV i).mem_nhds (hKV i he))
  have h := L.norm_iteratedFDeriv_comp_left (hat.of_le (show (m : ℕ∞ω) ≤ ∞ by simp)) le_rfl
  refine h.trans (mul_le_mul hL ?_ (norm_nonneg _) (norm_nonneg _))
  rw [norm_iteratedFDeriv_fderiv]
  exact hC (m + 1) (by omega) i e he

end OuterChartJetBounded

/-- Composition. The inner functions enter through their coordinates with
respect to the vectors `b k`; only their derivatives need to be bounded. -/
theorem OuterChartJetBounded.comp {κ : Type*} [Fintype κ] {V K : P → Set E} {g : P → E → ℝ}
    (hg : OuterChartJetBounded n V K g) (hV : ∀ i, IsOpen (V i)) (hKV : ∀ i, K i ⊆ V i)
    {u : κ → P → OuterChartPoint → ℝ} (hu : ∀ k, OuterChartSlope n ε Ω (u k)) (b : κ → E)
    {U : P → OuterChartPoint → E} (hU : ∀ i z, U i z = ∑ k, u k i z • b k)
    (hmap : ∀ i z, U i z ∈ V i) (hK : ∀ i, ∀ z ∈ Ω i, U i z ∈ K i) :
    OuterBounded n ε Ω fun i z ↦ g i (U i z) := by
  have hUs (i : P) : ContDiff ℝ ∞ (U i) := by
    rw [funext (hU i)]
    exact ContDiff.sum fun k _ ↦ ((hu k).1 i).smul contDiff_const
  have hs {g : P → E → ℝ} (hg : ∀ i, ContDiffOn ℝ ∞ (g i) (V i)) (i : P) :
      ContDiff ℝ ∞ fun z ↦ g i (U i z) :=
    contDiff_iff_contDiffAt.mpr fun z ↦
      ((hg i).contDiffAt ((hV i).mem_nhds (hmap i z))).comp z (hUs i).contDiffAt
  have hzero {n : ℕ} {g : P → E → ℝ} (hg : OuterChartJetBounded n V K g) :
      ∃ C, ∀ i, ∀ z ∈ Ω i, |g i (U i z)| ≤ C := by
    obtain ⟨C, hC⟩ := hg.2
    refine ⟨C, fun i z hz ↦ ?_⟩
    have h := hC 0 (Nat.zero_le n) i _ (hK i z hz)
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  induction n generalizing g with
  | zero =>
    obtain ⟨C, hC⟩ := hzero hg
    refine ⟨hs hg.1, C, fun w hw i z hz ↦ ?_⟩
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)]
    exact hC i z hz
  | succ n ih =>
    obtain ⟨C, hC⟩ := hzero hg
    refine (OuterChartSlope.of_letters (hs hg.1) fun c ↦ ?_).bounded hC
    have hterm (k : κ) : OuterBounded n ε Ω fun i z ↦
        inwardTraceDirectional (outerScaledLetter (ε i) c) (u k i) z *
          fderiv ℝ (g i) (U i z) (b k) :=
      ((hu k).letter c).mul (ih (hg.directional hV hKV (b k)) fun k ↦ (hu k).mono (by omega))
    have e : (fun i ↦ inwardTraceDirectional (outerScaledLetter (ε i) c) fun z ↦ g i (U i z)) =
        fun i z ↦ ∑ k, inwardTraceDirectional (outerScaledLetter (ε i) c) (u k i) z *
          fderiv ℝ (g i) (U i z) (b k) := by
      funext i z
      have hUd : HasFDerivAt (U i) (∑ k, (fderiv ℝ (u k i) z).smulRight (b k)) z := by
        rw [funext (hU i)]
        exact HasFDerivAt.fun_sum fun k _ ↦
          (((hu k).1 i).differentiable (by simp) z).hasFDerivAt.smul_const (b k)
      have hgd := (((hg.1 i).contDiffAt ((hV i).mem_nhds (hmap i z))).differentiableAt
        (by simp)).hasFDerivAt.comp z hUd
      have h := congrArg (fun D : OuterChartPoint →L[ℝ] ℝ ↦ D (outerScaledLetter (ε i) c))
        hgd.fderiv
      refine h.trans ?_
      change fderiv ℝ (g i) (U i z) ((∑ k, (fderiv ℝ (u k i) z).smulRight (b k))
        (outerScaledLetter (ε i) c)) = _
      rw [sum_apply, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ContinuousLinearMap.smulRight_apply, map_smul, smul_eq_mul]
      rfl
    rw [e]
    exact OuterBounded.sum _ hterm

end Compose

end NLW

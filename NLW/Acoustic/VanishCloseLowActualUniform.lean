module

public import NLW.Acoustic.VanishCloseLowActualGapJets

import all NLW.Acoustic.VanishCloseLowPreMetricSymbol
import all NLW.Acoustic.VanishCloseLowActualGapJets
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform estimates for the metric error of the low window

Step 1 of the proof of Lemma 8.11. The actual metrics are smooth with twelve bounded spatial jets
and converge to the frozen metric in eight spatial jets, uniformly for nonnegative times. The tests
are formed with smooth metrics near the frozen one. The divided test times the difference of the
exponents of the signed fields is then small in eight jets at large frequencies, and has twelve
bounded jets.

* `VanishCloseLowActualMetric`: the properties of the actual metrics.
* `exists_vanishCloseLowGap_jets_le`: boundedness.
* `eventually_vanishCloseLowGap_jets_le`: smallness.
-/

public section

noncomputable section

open Asymptotics Filter Function Set Metric
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "J" => japaneseBracket
local notation "Slot" => WeylPhaseAmbient × Space × Space × ℝ
local notation "Metric₃" => (WeylPhaseAmbient × Space → Space →L[ℝ] Space)

/-- The properties of the metrics of the actual rows at angular frequencies: ellipticity, twelve
uniformly bounded jets, and convergence in eight jets to the frozen metric, uniformly at
nonnegative times. -/
structure VanishCloseLowActualMetric (outer c D : ℝ) (B : Metric₃)
    (phase : ℕ → ℝ → WeylPhaseAmbient) (A : ℕ → ℝ → Space → Space →L[ℝ] Space) : Prop where
  smooth : ∀ k t, ContDiff ℝ ∞ (A k t)
  measurable : ∀ k, Measurable fun x : ℝ × Space ↦ A k x.1 x.2
  elliptic : ∀ k t y v, c * ‖v‖ ^ 2 ≤ ⟪v, A k t y v⟫_ℝ
  jets : ∀ j ≤ 12, ∀ k t, ∀ y ∈ closedBall (0 : Space) (outer + 1),
    ‖iteratedFDeriv ℝ j (A k t) y‖ ≤ D
  close : ∀ j ≤ 8, ∀ ε > 0, ∀ᶠ k in atTop, ∀ t ≥ 0, ∀ y ∈ closedBall (0 : Space) (outer + 1),
    ‖iteratedFDeriv ℝ j (A k t) y - iteratedFDeriv ℝ j (fun x ↦ B (phase k t, x)) y‖ ≤ ε

variable {outer c D u₁ : ℝ} {B : Metric₃} {phase : ℕ → ℝ → WeylPhaseAmbient}
  {A : ℕ → ℝ → Space → Space →L[ℝ] Space} {H : ℕ → ℝ → ℝ} {χ ρ : Space → ℂ} {g : Slot → ℂ}
  {ζ : ℝ → ℝ}

/-- Outside the ball of the cutoff all jets of the symbol vanish. -/
private theorem lowGap_jet_eq_zero {r : ℝ} (hχr : tsupport χ ⊆ closedBall (0 : Space) r)
    {M₁ M₂ : Space → Space →L[ℝ] Space} {p : WeylPhaseAmbient} {h : ℝ} {ξ y : Space}
    (hy : y ∉ closedBall (0 : Space) r) (j : ℕ) :
    iteratedFDeriv ℝ j (vanishCloseLowGap χ ρ g ζ M₁ M₂ p h ξ) y = 0 := by
  have hs : support (vanishCloseLowGap χ ρ g ζ M₁ M₂ p h ξ) ⊆ support χ := fun x hx hz ↦
    hx (by simp only [vanishCloseLowGap, hz, zero_mul, mul_zero])
  by_contra hne
  exact hy (hχr (closure_mono hs (support_iteratedFDeriv_subset (𝕜 := ℝ) j hne)))

private theorem lowGap_slice_jets {B' : Metric₃} {m : ℕ} (hB' : ContDiff ℝ m B') {I : Type*}
    {L : Filter I} {p : I → WeylPhaseAmbient} {y : I → Space} {r : ℝ}
    (hp : ∀ a, p a ∈ weylPhaseTorus) (hy : ∀ a, y a ∈ closedBall (0 : Space) r) :
    LowPreJetClose L m y (fun a x ↦ B' (p a, x)) fun a x ↦ B' (p a, x) := by
  refine .refl (fun a ↦ (hB'.comp (contDiff_const.prodMk contDiff_id)).contDiffAt) fun k hk ↦ ?_
  have hBk : ContDiff ℝ k B' := hB'.of_le (by exact_mod_cast hk)
  exact (isBigO_of_le L fun a ↦ norm_iteratedFDeriv_spatial_restriction_le hBk).trans
    (isBigO_lowPre_of_isCompact (hBk.continuous_iteratedFDeriv le_rfl)
      (isCompact_weylPhaseTorus.prod (isCompact_closedBall (0 : Space) r))
      (c := fun a ↦ (p a, y a)) fun a ↦ ⟨hp a, hy a⟩)

/-- The metric error has twelve jets which are bounded uniformly in the time and the frequency. -/
theorem exists_vanishCloseLowGap_jets_le (hA : VanishCloseLowActualMetric outer c D B phase A)
    (hc : 0 < c) (hu₁ : u₁ < 1) (hg₀ : ∀ x : Slot, u₁ ≤ x.2.2.2 → g x = 0) (hχ : ContDiff ℝ ∞ χ)
    (hχr : tsupport χ ⊆ closedBall (0 : Space) (outer + 1)) (hg : ContDiff ℝ ∞ g)
    (hζ : ContDiff ℝ ∞ ζ) (hρ : ∀ ξ, ‖ρ ξ‖ ≤ 1) (hp : ∀ k t, phase k t ∈ weylPhaseTorus)
    (hH : ∀ k t, 0 < H k t) {B' : Metric₃} (hB' : ContDiff ℝ ∞ B')
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B' (p, y) v⟫_ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ 12, ∀ k t ξ y, ‖iteratedFDeriv ℝ j (vanishCloseLowGap χ ρ g ζ (A k t)
      (fun x ↦ B' (phase k t, x)) (phase k t) (H k t) ξ) y‖ ≤ C := by
  let I := (ℕ × ℝ) × Space × closedBall (0 : Space) (outer + 1)
  obtain ⟨D', hD'₁, hD'⟩ := exists_lowPre_metric_bound hB'.continuous (outer + 1)
  let y (a : I) : Space := a.2.2
  have hy (a : I) : y a ∈ closedBall (0 : Space) (outer + 1) := a.2.2.property
  have hself : LowPreJetClose (⊤ : Filter I) 12 y (fun a ↦ A a.1.1 a.1.2) fun a ↦ A a.1.1 a.1.2 :=
    .refl (fun a ↦ ((hA.smooth _ _).of_le (by simp)).contDiffAt) fun k hk ↦
      IsBigO.of_bound D (.of_forall fun a ↦ by
        simpa only [norm_one, mul_one] using hA.jets k hk a.1.1 a.1.2 _ (hy a))
  have h0 (a : I) : ‖A a.1.1 a.1.2 (y a)‖ ≤ D := by
    simpa only [norm_iteratedFDeriv_zero] using hA.jets 0 (Nat.zero_le _) a.1.1 a.1.2 _ (hy a)
  have hO (j : ℕ) (hj : j ≤ 12) := isBigO_vanishCloseLowGap (L := (⊤ : Filter I)) (D := max D D')
    (p := fun a ↦ phase a.1.1 a.1.2) (H := fun a ↦ H a.1.1 a.1.2) (ξ := fun a ↦ a.2.1) hc hu₁ hg₀ hχ
    hg hζ hρ (fun a ↦ hA.elliptic a.1.1 a.1.2)
    (M₂ := fun a x ↦ B' (phase a.1.1 a.1.2, x)) (fun a ↦ hEll _ (hp _ _))
    (fun a ↦ (h0 a).trans (le_max_left _ _))
    (fun a ↦ (hD' _ (hp _ _) _ (hy a)).trans (le_max_right _ _)) hself
    (lowGap_slice_jets (hB'.of_le (by simp)) (fun a ↦ hp _ _) hy) (fun a ↦ hp _ _)
    (fun a ↦ hH _ _) hy hj
  choose C hC using fun j : Fin 13 ↦ isBigO_top.1 (hO j (Nat.le_of_lt_succ j.2))
  have hC₀ (j : Fin 13) : 0 ≤ max (C j) 0 := le_max_right _ _
  refine ⟨∑ j, max (C j) 0, Finset.sum_nonneg fun j _ ↦ hC₀ j, fun j hj k t ξ y ↦ ?_⟩
  by_cases h : y ∈ closedBall (0 : Space) (outer + 1)
  · have h₁ := hC ⟨j, Nat.lt_succ_of_le hj⟩ ((k, t), ξ, ⟨y, h⟩)
    rw [norm_one, mul_one] at h₁
    exact h₁.trans ((le_max_left _ _).trans
      (Finset.single_le_sum (f := fun j ↦ max (C j) 0) (fun j _ ↦ hC₀ j) (Finset.mem_univ _)))
  · rw [lowGap_jet_eq_zero hχr h, norm_zero]
    exact Finset.sum_nonneg fun j _ ↦ hC₀ j

/-- For smooth metrics near the frozen one, the metric error is small in eight jets at large
frequencies, at all late members of the sequence and all nonnegative times. -/
theorem eventually_vanishCloseLowGap_jets_le (hA : VanishCloseLowActualMetric outer c D B phase A)
    (hc : 0 < c) (hB : ContDiff ℝ 8 B) (hu₁ : u₁ < 1) (hg₀ : ∀ x : Slot, u₁ ≤ x.2.2.2 → g x = 0)
    (hχ : ContDiff ℝ ∞ χ) (hχr : tsupport χ ⊆ closedBall (0 : Space) (outer + 1))
    (hg : ContDiff ℝ ∞ g) (hζ : ContDiff ℝ ∞ ζ) (hρ : ∀ ξ, ‖ρ ξ‖ ≤ 1)
    (hp : ∀ k t, phase k t ∈ weylPhaseTorus) (hH : ∀ k t, 0 < H k t) {B' : ℕ → Metric₃}
    (hB' : ∀ i, ContDiff ℝ ∞ (B' i))
    (hEll : ∀ i, ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B' i (p, y) v⟫_ℝ)
    (hclose : ∀ j ≤ 8, ∀ ε > 0, ∀ᶠ i in atTop, ∀ p ∈ weylPhaseTorus,
      ∀ y ∈ closedBall (0 : Space) (outer + 1), ‖iteratedFDeriv ℝ j (fun x ↦ B' i (p, x)) y -
        iteratedFDeriv ℝ j (fun x ↦ B (p, x)) y‖ ≤ ε) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∃ Λ : ℝ, ∀ᶠ k in atTop, ∀ t ≥ 0, ∀ ξ, Λ ≤ J ξ → ∀ j ≤ 8, ∀ y,
      ‖iteratedFDeriv ℝ j (vanishCloseLowGap χ ρ g ζ (A k t)
        (fun x ↦ B' i (phase k t, x)) (phase k t) (H k t) ξ) y‖ ≤ ε := by
  by_contra hcon
  have hcon' := (Filter.not_eventually.1 hcon).and_eventually (hclose 0 (Nat.zero_le _) 1 one_pos)
  obtain ⟨i, hi, hbad⟩ := Filter.extraction_of_frequently_atTop hcon'
  have hbad₁ (n : ℕ) : ∃ (k : ℕ) (t : ℝ) (ξ : Space) (j : ℕ) (y : Space), n ≤ k ∧ 0 ≤ t ∧
      (n : ℝ) + 2 ≤ J ξ ∧ j ≤ 8 ∧ ε < ‖iteratedFDeriv ℝ j (vanishCloseLowGap χ ρ g ζ (A k t)
        (fun x ↦ B' (i n) (phase k t, x)) (phase k t) (H k t) ξ) y‖ := by
    have h := (hbad n).1
    push Not at h
    obtain ⟨k, hk, t, ht, ξ, hξ, j, hj, y, hy⟩ :=
      ((h (n + 2)).and_eventually (eventually_ge_atTop n)).exists.imp fun k hk ↦ And.symm hk
    exact ⟨k, t, ξ, j, y, hk, ht, hξ, hj, hy⟩
  choose k t ξ j y hk ht hξ hj hbig using hbad₁
  have hkt : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  have hy (n : ℕ) : y n ∈ closedBall (0 : Space) (outer + 1) := by
    by_contra h
    have hb := hbig n
    rw [lowGap_jet_eq_zero hχr h, norm_zero] at hb
    exact absurd hb hε.not_gt
  obtain ⟨D', hD'₁, hD'⟩ := exists_lowPre_metric_bound hB.continuous (outer + 1)
  have hDn (n : ℕ) : ‖B' (i n) (phase (k n) (t n), y n)‖ ≤ D' + 1 := by
    have h := (hbad n).2 _ (hp (k n) (t n)) (y n) (hy n)
    have h₀ : ‖B' (i n) (phase (k n) (t n), y n) - B (phase (k n) (t n), y n)‖ ≤ 1 := by
      simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub,
        LinearIsometryEquiv.norm_map] at h
      exact h
    have h₁ := norm_le_norm_sub_add (B' (i n) (phase (k n) (t n), y n)) (B (phase (k n) (t n), y n))
    linarith only [h₀, h₁, hD' _ (hp (k n) (t n)) _ (hy n)]
  have h0 (n : ℕ) : ‖A (k n) (t n) (y n)‖ ≤ D := by
    simpa only [norm_iteratedFDeriv_zero] using hA.jets 0 (Nat.zero_le _) (k n) (t n) _ (hy n)
  have hslice := lowPreJetClose_slice_of_tendsto (L := (atTop : Filter ℕ)) hB
    (fun i ↦ (hB' i).of_le (by simp)) hclose hi.tendsto_atTop (p := fun n ↦ phase (k n) (t n))
    (fun n ↦ hp _ _) hy
  have hcl : LowPreJetClose (atTop : Filter ℕ) 8 y (fun n ↦ A (k n) (t n))
      fun n x ↦ B' (i n) (phase (k n) (t n), x) := by
    refine ⟨fun n ↦ ((hA.smooth _ _).of_le (by simp)).contDiffAt, hslice.left, fun j hj ↦ ?_,
      fun j hj ↦ ?_⟩
    · exact ((hslice.close j hj).isBigO.add (hslice.bounded j hj)).congr_left fun n ↦
        sub_add_cancel _ _
    · have h₁ : (fun n ↦ iteratedFDeriv ℝ j (A (k n) (t n)) (y n) -
          iteratedFDeriv ℝ j (fun x ↦ B (phase (k n) (t n), x)) (y n)) =o[atTop]
            fun _ ↦ (1 : ℝ) := by
        refine IsLittleO.of_bound fun e he ↦ ?_
        filter_upwards [hkt.eventually (hA.close j hj e he)] with n hn
        simpa only [norm_one, mul_one] using hn _ (ht n) _ (hy n)
      exact (h₁.sub (hslice.close j hj)).congr_left fun n ↦ by abel
  have hξ₂ (n : ℕ) : 2 ≤ J (ξ n) := by linarith only [hξ n, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hξt : Tendsto (fun n ↦ J (ξ n)) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by linarith only [hξ n]) tendsto_natCast_atTop_atTop
  have ho (j : ℕ) (hj : j ≤ 8) := isLittleO_vanishCloseLowGap (L := (atTop : Filter ℕ))
    (D := max D (D' + 1)) (p := fun n ↦ phase (k n) (t n)) (H := fun n ↦ H (k n) (t n)) (χ := χ) (ρ := ρ) (g := g) (ζ := ζ) hc hu₁
    hg₀ hχ hg hζ hρ (fun n ↦ hA.elliptic _ _) (fun n ↦ hEll _ _ (hp _ _))
    (fun n ↦ (h0 n).trans (le_max_left _ _)) (fun n ↦ (hDn n).trans (le_max_right _ _)) hcl hξ₂ hξt
    (fun n ↦ hp _ _) (fun n ↦ hH _ _) hy hj
  have hall : ∀ᶠ n in atTop, ∀ j ∈ Finset.range 9, ‖iteratedFDeriv ℝ j (vanishCloseLowGap χ ρ g ζ
      (A (k n) (t n)) (fun x ↦ B' (i n) (phase (k n) (t n), x)) (phase (k n) (t n))
        (H (k n) (t n)) (ξ n)) (y n)‖ ≤ ε := by
    refine (Finset.range 9).eventually_all.2 fun j hj ↦ ?_
    filter_upwards [(ho j (Nat.le_of_lt_succ (Finset.mem_range.1 hj))).bound hε] with n hn
    simpa only [norm_one, mul_one] using hn
  obtain ⟨n, hn⟩ := hall.exists
  exact absurd (hn (j n) (Finset.mem_range.2 (Nat.lt_succ_of_le (hj n)))) (hbig n).not_ge

end NLW

module

public import NLW.Acoustic.VanishCloseLowActualCoordinate
public import NLW.Acoustic.VanishCloseLowActualEvolve

import all NLW.Acoustic.VanishCloseLowActualSystem
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The frequency cutoff of the carrier system

Lemma 8.7. The cutoff `Π₀ = χ₀(H⟨ξ⟩)` commutes with an operator of order `j` up to an operator of
order `j - 1`, uniformly in the scale. The cut carrier system therefore has a forcing which is small
in the weight `r = 0` or `-1` when `u` and the source `G` are small in the weight `r` and `w` in the
weight `r + 1`.

* `VanishCloseLowActualCutoffProfile`: the profile of the cutoff.
* `exists_lowActual_cutoff_symbol`: the cutoff is a symbol of order zero, uniformly in the scale.
* `exists_lowActual_commutator_le`: its commutators.
* `vanishCloseLowActualCutError`, `exists_lowActual_cut_error_le`: the forcing of a cut row.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "J" => japaneseBracket
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Op" => vanishCloseLowActualSymbolOp
local notation "Le" => VanishCloseLowActualLe

/-- The profile of the frequency cutoff: smooth, one below `Λ₁` and zero above `Λ₀`. -/
structure VanishCloseLowActualCutoffProfile (Λ₁ Λ₀ : ℝ) (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  one : ∀ a, a ≤ Λ₁ → χ a = 1
  zero : ∀ a, Λ₀ ≤ a → χ a = 0

/-- The cutoff `χ(H⟨ξ⟩)` on the Fourier side. -/
@[expose] def vanishCloseLowActualBand (χ : ℝ → ℝ) (H : ℝ → ℝ) (t : ℝ) (ξ : Space) : ℂ :=
  (χ (H t * J ξ) : ℂ)

/-- The time derivative of the cutoff when `H' = -δH`. -/
@[expose] def vanishCloseLowActualBandRate (δ : ℝ) (χ : ℝ → ℝ) (H : ℝ → ℝ) (t : ℝ) (ξ : Space) : ℂ :=
  ((-δ * (H t * J ξ * deriv χ (H t * J ξ)) : ℝ) : ℂ)

section Cutoff

variable {Λ₁ Λ₀ δ : ℝ} {χ H : ℝ → ℝ}

private theorem exists_jets_le (h : VanishCloseLowActualCutoffProfile Λ₁ Λ₀ χ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n ≤ 14, ∀ a, ‖iteratedFDeriv ℝ n (fun a ↦ (χ a : ℂ)) a‖ ≤ B := by
  let f (a : ℝ) : ℂ := χ a
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp h.smooth
  have hc (n : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ a, ‖iteratedFDeriv ℝ n f a‖ ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := Λ₁) (b := Λ₀)).exists_bound_of_continuousOn
      (hf.continuous_iteratedFDeriv (m := n) (by exact_mod_cast le_top)).continuousOn
    have hconst (c : ℝ) (hc : ‖(c : ℂ)‖ ≤ 1) (a : ℝ) :
        ‖iteratedFDeriv ℝ n (fun _ : ℝ ↦ (c : ℂ)) a‖ ≤ 1 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rwa [norm_iteratedFDeriv_zero]
      · rw [iteratedFDeriv_const_of_ne hn.ne', Pi.zero_apply, norm_zero]
        exact zero_le_one
    refine ⟨max B 1, zero_le_one.trans (le_max_right _ _), fun a ↦ ?_⟩
    rcases lt_or_ge a Λ₁ with ha | ha
    · have he : f =ᶠ[𝓝 a] fun _ ↦ ((1 : ℝ) : ℂ) := by
        filter_upwards [Iio_mem_nhds ha] with b hb
        simp only [f, h.one b (le_of_lt hb)]
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ he n).self_of_nhds]
      exact (hconst 1 (by simp) a).trans (le_max_right _ _)
    rcases lt_or_ge Λ₀ a with ha' | ha'
    · have he : f =ᶠ[𝓝 a] fun _ ↦ ((0 : ℝ) : ℂ) := by
        filter_upwards [Ioi_mem_nhds ha'] with b hb
        simp only [f, h.zero b (le_of_lt hb)]
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ he n).self_of_nhds]
      exact (hconst 0 (by simp) a).trans (le_max_right _ _)
    · exact (hB a ⟨ha, ha'⟩).trans (le_max_left _ _)
  choose B hB₀ hB using hc
  exact ⟨∑ n ∈ Finset.range 15, B n, Finset.sum_nonneg fun n _ ↦ hB₀ n, fun n hn a ↦
    (hB n a).trans (Finset.single_le_sum (f := B) (fun n _ ↦ hB₀ n)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hn)))⟩

private theorem root_id (ξ : Space) :
    vanishCloseLowActualRoot (ContinuousLinearMap.id ℝ Space) ξ = J ξ := by
  rw [vanishCloseLowActualRoot, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
    japaneseBracket]

/-- The cutoff is a symbol of order zero, uniformly in the scale. -/
theorem exists_lowActual_cutoff_symbol (K : Set Space) (y₀ : Space)
    (h : VanishCloseLowActualCutoffProfile Λ₁ Λ₀ χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : ℝ → ℝ}, (∀ t, 0 < H t) → Measurable H →
      VanishCloseLowActualSymbol K y₀ 0 C fun t _ ξ ↦ vanishCloseLowActualBand χ H t ξ := by
  obtain ⟨B, hB₀, hB⟩ := exists_jets_le h
  obtain ⟨C, hC₀, hC⟩ := exists_lowActual_profile_symbol K y₀ 1 Λ₀ B one_pos hB₀
  refine ⟨C, hC₀, fun {H} hH hHm ↦ ?_⟩
  have hfield : VanishCloseLowActualField K y₀ 1 fun _ _ ↦ ContinuousLinearMap.id ℝ Space := by
    refine ⟨fun _ ↦ contDiff_const, measurable_const, fun _ _ _ ↦ rfl, fun t n _ y ↦ ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [norm_iteratedFDeriv_zero]
      exact ContinuousLinearMap.norm_id_le
    · rw [iteratedFDeriv_const_of_ne hn.ne', Pi.zero_apply, norm_zero]
      exact zero_le_one
  have hprof : VanishCloseLowActualProfile Λ₀ B fun _ a ↦ (χ a : ℂ) :=
    ⟨fun _ ↦ Complex.ofRealCLM.contDiff.comp h.smooth,
      (Complex.measurable_ofReal.comp h.smooth.continuous.measurable).comp measurable_snd,
      fun _ n hn a ↦ hB n hn a, fun _ a ha ↦ by rw [h.zero a ha.le, Complex.ofReal_zero]⟩
  have h₁ := hC hfield (fun t y v ↦ by
    rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, one_mul]) hprof hH hHm
  simp only [root_id] at h₁
  exact h₁

/-- The cutoff and its rate are bounded, measurable, and supported in `H⟨ξ⟩ ≤ Λ₀`. -/
theorem exists_lowActual_cutoff_le (δ : ℝ) (h : VanishCloseLowActualCutoffProfile Λ₁ Λ₀ χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (H : ℝ → ℝ), Measurable H → (∀ t, 0 < H t) →
      (Measurable (uncurry (vanishCloseLowActualBand χ H)) ∧
        Measurable (uncurry (vanishCloseLowActualBandRate δ χ H))) ∧
      ∀ t ξ, ‖vanishCloseLowActualBand χ H t ξ‖ ≤ C ∧ ‖vanishCloseLowActualBandRate δ χ H t ξ‖ ≤ C ∧
        (Λ₀ < H t * J ξ → vanishCloseLowActualBand χ H t ξ = 0 ∧
          vanishCloseLowActualBandRate δ χ H t ξ = 0) := by
  obtain ⟨B, hB₀, hB⟩ := exists_jets_le h
  have hd (a : ℝ) (ha : Λ₀ < a) : deriv χ a = 0 := by
    have he : χ =ᶠ[𝓝 a] fun _ ↦ 0 := by
      filter_upwards [Ioi_mem_nhds ha] with b hb
      exact h.zero b (le_of_lt hb)
    rw [he.deriv_eq, deriv_const]
  have hdc : Continuous (deriv χ) := h.smooth.continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := Λ₀)).exists_bound_of_continuousOn hdc.continuousOn
  have hχ (a : ℝ) : ‖(χ a : ℂ)‖ ≤ B := by
    simpa only [norm_iteratedFDeriv_zero] using hB 0 (by norm_num) a
  refine ⟨max B (|δ| * (|Λ₀| * |M|)), hB₀.trans (le_max_left _ _), fun H hHm hH ↦ ⟨⟨?_, ?_⟩,
    fun t ξ ↦ ⟨(hχ _).trans (le_max_left _ _), ?_, fun ht ↦ ⟨?_, ?_⟩⟩⟩⟩
  · have hm : Measurable fun x : FT ↦ H x.1 * J x.2 := (hHm.comp measurable_fst).mul
      (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd)
    exact Complex.measurable_ofReal.comp (h.smooth.continuous.measurable.comp hm)
  · have hm : Measurable fun x : FT ↦ H x.1 * J x.2 := (hHm.comp measurable_fst).mul
      (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd)
    exact Complex.measurable_ofReal.comp
      (measurable_const.mul (hm.mul (hdc.measurable.comp hm)))
  · refine le_trans ?_ (le_max_right _ _)
    have h₀ : 0 < H t * J ξ := mul_pos (hH t) (japaneseBracket_pos ξ)
    rw [vanishCloseLowActualBandRate, Complex.norm_real, norm_mul, norm_neg, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg δ)
    rcases le_or_gt (H t * J ξ) Λ₀ with h₁ | h₁
    · rw [norm_mul]
      refine mul_le_mul ?_ ((hM _ ⟨h₀.le, h₁⟩).trans (le_abs_self M)) (norm_nonneg _) (abs_nonneg _)
      rw [Real.norm_of_nonneg h₀.le]
      exact h₁.trans (le_abs_self _)
    · rw [hd _ h₁, mul_zero, norm_zero]
      positivity
  · rw [vanishCloseLowActualBand, h.zero _ ht.le, Complex.ofReal_zero]
  · rw [vanishCloseLowActualBandRate, hd _ ht, mul_zero, mul_zero, Complex.ofReal_zero]

/-- The time derivative of the cutoff. -/
theorem hasDerivAt_vanishCloseLowActualBand (h : VanishCloseLowActualCutoffProfile Λ₁ Λ₀ χ)
    (hH : ∀ t, HasDerivAt H (-δ * H t) t) (t : ℝ) (ξ : Space) :
    HasDerivAt (fun s ↦ vanishCloseLowActualBand χ H s ξ)
      (vanishCloseLowActualBandRate δ χ H t ξ) t := by
  have h₁ := ((h.smooth.differentiable (by simp) (H t * J ξ)).hasDerivAt.comp t
    ((hH t).mul_const (J ξ))).ofReal_comp
  refine h₁.congr_deriv ?_
  rw [vanishCloseLowActualBandRate]
  congr 1
  ring

end Cutoff

section Commutator

variable {K : Set Space} {y₀ : Space}

/-- The commutator of a function of the frequency of order zero with an operator of order `j` has
order `j - 1`. -/
theorem exists_lowActual_commutator_le (hK : IsCompact K) (hy₀ : y₀ ∉ K) {j r r' M : ℝ}
    (hM : 0 ≤ M) (hj : j ∈ Icc (-2 : ℝ) 3) (hr : r' = r + (j - 1)) (hrr : |r| + |r'| ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : ℝ → Space → ℂ} {s : Sym} {u : FT → ℂ} {ε : ℝ},
      VanishCloseLowActualSymbol K y₀ 0 M (fun t _ ξ ↦ m t ξ) →
      VanishCloseLowActualSymbol K y₀ j M s → VanishCloseLowActualDecay u → Le r' u ε →
      Le r (fun x ↦ m x.1 x.2 * Op y₀ s u x - Op y₀ s (fun x ↦ m x.1 x.2 * u x) x) (C * ε) := by
  have h₀ : (0 : ℝ) ∈ Icc (-2 : ℝ) 3 := by norm_num
  have hj' : |j| ≤ 4 := abs_le.2 ⟨by linarith only [hj.1], by linarith only [hj.2]⟩
  obtain ⟨C, hC₀, hC⟩ := exists_lowActual_symbol_comp_decay_le hK hy₀ (j := 0) (k := j) (r := r)
    (r' := r') hM h₀ hj (by rwa [zero_add]) (by rw [hr]; ring) hrr
  obtain ⟨C', hC₀', hC'⟩ := exists_lowActual_symbol_comp_decay_le hK hy₀ (j := j) (k := 0) (r := r)
    (r' := r') hM hj h₀ (by rwa [add_zero]) (by rw [hr]; ring) hrr
  refine ⟨C + C', add_nonneg hC₀ hC₀', fun {m s u ε} hm hs hud hu ↦ ?_⟩
  have h₁ := (hC hm hs hud hu).sub (hC' hs hm hud hu)
  rw [← add_mul] at h₁
  refine (congrArg (Le r · ((C + C') * ε)) (funext fun x ↦ ?_)).mp h₁
  have h₂ : (fun t y ξ ↦ s t y ξ * m t ξ : Sym) = fun t y ξ ↦ m t ξ * s t y ξ :=
    funext fun t ↦ funext fun y ↦ funext fun ξ ↦ mul_comm _ _
  rw [h₂, vanishCloseLowActualSymbolOp_multiplier,
    funext (vanishCloseLowActualSymbolOp_multiplier y₀ m u)]
  ring

/-- The forcing of a row after the cutoff `m`: the rate `m'` of the cutoff, the damping `c`, the
commutators with the drift `d` and with the square `l`, and the lower order part `G` of the source. -/
@[expose] def vanishCloseLowActualCutError (y₀ : Space) (m m' : ℝ → Space → ℂ) (d l : Sym) (κ : ℝ → ℂ)
    (c : ℂ) (u w G : FT → ℂ) (x : FT) : ℂ :=
  m' x.1 x.2 * u x - c * (m x.1 x.2 * u x) -
      Complex.I * (m x.1 x.2 * Op y₀ d u x - Op y₀ d (fun x ↦ m x.1 x.2 * u x) x) +
    κ x.1 * ((m x.1 x.2 * Op y₀ l w x - Op y₀ l (fun x ↦ m x.1 x.2 * w x) x) + m x.1 x.2 * G x)

/-- The forcing of a cut row in the weights `0` and `-1`. The field `w` is used one weight higher, and
the coefficient `κ` only through its bound at positive times. -/
theorem exists_lowActual_cut_error_le (hK : IsCompact K) (hy₀ : y₀ ∉ K) {r M : ℝ} (hM : 0 ≤ M)
    (hr : r = 0 ∨ r = -1) (c : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m m' : ℝ → Space → ℂ} {d l : Sym} {κ : ℝ → ℂ} {u w G : FT → ℂ}
      {ε σ σ' N : ℝ}, VanishCloseLowActualSymbol K y₀ 0 M (fun t _ ξ ↦ m t ξ) →
      Measurable (uncurry m) → Measurable (uncurry m') → (∀ t ξ, ‖m t ξ‖ ≤ M ∧ ‖m' t ξ‖ ≤ M) →
      VanishCloseLowActualSymbol K y₀ 1 M d → VanishCloseLowActualSymbol K y₀ 2 M l →
      Measurable κ → 0 ≤ N → (∀ t > 0, ‖κ t‖ ≤ N) →
      VanishCloseLowActualDecay u → VanishCloseLowActualDecay w →
      (∀ t ≤ 0, ∀ ξ, w (t, ξ) = 0 ∧ G (t, ξ) = 0) → Le r u ε → Le (r + 1) w σ → Le r G σ' →
      Le r (vanishCloseLowActualCutError y₀ m m' d l κ c u w G) (C * (ε + N * (σ + σ'))) := by
  have hr₁ : |r| + |r| ≤ 2 := by rcases hr with rfl | rfl <;> norm_num
  have hr₂ : |r| + |r + 1| ≤ 2 := by rcases hr with rfl | rfl <;> norm_num
  obtain ⟨C, hC₀, hC⟩ := exists_lowActual_commutator_le hK hy₀ (j := 1) (r := r) (r' := r) hM
    (by norm_num) (by ring) hr₁
  obtain ⟨C', hC₀', hC'⟩ := exists_lowActual_commutator_le hK hy₀ (j := 2) (r := r) (r' := r + 1) hM
    (by norm_num) (by ring) hr₂
  refine ⟨(M + ‖c‖ * M + C) + (C' + M), by positivity, ?_⟩
  intro m m' d l κ u w G ε σ σ' N hm hmm hmm' hmM hd hl hκ hN hκN hud hwd hzero hu hw hG
  have hmx : Measurable fun x : FT ↦ m x.1 x.2 := hmm
  have hmx' : Measurable fun x : FT ↦ m' x.1 x.2 := hmm'
  have h₁ := hu.mul hmx' hM fun x _ ↦ (hmM x.1 x.2).2
  have h₂ := (hu.mul hmx hM fun x _ ↦ (hmM x.1 x.2).1).mul (measurable_const (a := c)) (norm_nonneg c)
    fun x _ ↦ le_rfl
  have h₃ := (hC hm hd hud hu).mul (measurable_const (a := Complex.I)) zero_le_one
    fun x _ ↦ Complex.norm_I.le
  have h₄ := (hC' hm hl hwd hw).add (hG.mul hmx hM fun x _ ↦ (hmM x.1 x.2).1)
  have h₅ := h₄.mul (hκ.comp measurable_fst) hN fun x hx ↦ hκN x.1 (by
    by_contra ht
    refine hx ?_
    have hw₀ (ξ : Space) : w (x.1, ξ) = 0 := (hzero x.1 (not_lt.1 ht) ξ).1
    have hG₀ : G x = 0 := (hzero x.1 (not_lt.1 ht) x.2).2
    have h₆ := vanishCloseLowActualSymbolOp_eq_zero (y₀ := y₀) l (u := w) hw₀ x.2
    have h₇ := vanishCloseLowActualSymbolOp_eq_zero (y₀ := y₀) l (u := fun x ↦ m x.1 x.2 * w x)
      (t := x.1) (fun ξ ↦ by rw [hw₀, mul_zero]) x.2
    change m x.1 x.2 * Op y₀ l w (x.1, x.2) - Op y₀ l (fun x ↦ m x.1 x.2 * w x) (x.1, x.2) +
      m x.1 x.2 * G x = 0
    rw [h₆, h₇, hG₀]
    ring)
  refine (((h₁.sub h₂).sub h₃).add h₅).mono ?_
  have hε := hu.nonneg
  have hσ := hw.nonneg
  have hσ' := hG.nonneg
  have hA : 0 ≤ M + ‖c‖ * M + C := by positivity
  have hB : 0 ≤ C' + M := by positivity
  calc _ = (M + ‖c‖ * M + C) * ε + N * (C' * σ + M * σ') := by ring
    _ ≤ (M + ‖c‖ * M + C) * (ε + N * (σ + σ')) + (C' + M) * (ε + N * (σ + σ')) := by
      refine add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hA) ?_
      have h₈ : C' * σ + M * σ' ≤ (C' + M) * (σ + σ') := by
        nlinarith only [mul_nonneg hC₀' hσ', mul_nonneg hM hσ]
      calc _ ≤ N * ((C' + M) * (σ + σ')) := mul_le_mul_of_nonneg_left h₈ hN
        _ = (C' + M) * (N * (σ + σ')) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hε) hB
    _ = _ := by ring

end Commutator

end NLW

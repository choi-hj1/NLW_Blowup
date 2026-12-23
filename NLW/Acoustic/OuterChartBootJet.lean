module

public import NLW.Acoustic.BaseFamilyOuterBootGeometry
public import Mathlib.Data.Multiset.Antidiagonal

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Jets of scaled derivatives on the outgoing charts

Section 4.4, before (4.25): the fields `(ε² ∂ₛ)^m ∂^l u` with spatial derivatives in the independent
variables `Θ, y`. A jet is indexed by the multiset of its derivative letters, so the order of
differentiation does not matter, and products follow the rule of Leibniz over the splittings of the
multiset.
-/

public section

namespace NLW

open Set Multiset
open scoped Topology

/-- The derivative letters: `none` is `ε² ∂ₛ`, and `some j` is the derivative at fixed `Θ` or fixed
`y` in the chart direction `j`. -/
abbrev ChartMixed := Option BootLetter

/-- A field on the chart together with its scaled derivatives. -/
abbrev ChartJet := Multiset ChartMixed → ℝ → BootPlane → ℝ

/-- Jet relations through order `K`: continuity on `[a, b]`, and on `(a, b)` the
identities for the time and spatial derivatives, the time one with factor `(ε²)⁻¹`.
When `ε ≠ 0` and `a < b`, `u` consists of the scaled derivatives of `u 0`. For
`ε = 0` the factor `(ε²)⁻¹` is zero and the entries with time letters are not
determined by `u 0`. -/
structure IsChartJet (ε a b : ℝ) (K : ℕ) (u : ChartJet) : Prop where
  cont : ∀ s : Multiset ChartMixed, card s ≤ K →
    ContinuousOn (fun z : ℝ × BootPlane ↦ u s z.1 z.2) (Icc a b ×ˢ univ)
  time : ∀ s : Multiset ChartMixed, card s < K → ∀ t ∈ Ioo a b, ∀ x,
    HasDerivAt (u s · x) ((ε ^ 2)⁻¹ * u (none ::ₘ s) t x) t
  space : ∀ s : Multiset ChartMixed, card s < K → ∀ t ∈ Ioo a b, ∀ j r x,
    HasDerivAt (fun r ↦ u s t (x + bootCurve j r)) (u (some j ::ₘ s) t (x + bootCurve j r)) r

namespace ChartJet

/-- The jet of one further derivative. -/
@[expose] def shift (c : ChartMixed) (u : ChartJet) : ChartJet := fun s ↦ u (c ::ₘ s)

/-- The jet of a product, by the rule of Leibniz. -/
@[expose] noncomputable def mul (u v : ChartJet) : ChartJet := fun s t x ↦
  ((antidiagonal s).map fun p ↦ u p.1 t x * v p.2 t x).sum

/-- The jet of the evolution variable. -/
@[expose] noncomputable def clock (ε : ℝ) : ChartJet := fun s t _ ↦
  if s = 0 then t else if s = {none} then ε ^ 2 else 0

theorem mul_nil (u v : ChartJet) (t : ℝ) (x : BootPlane) : mul u v 0 t x = u 0 t x * v 0 t x := by
  simp [mul]

theorem mul_cons (u v : ChartJet) (c : ChartMixed) (s : Multiset ChartMixed) (t : ℝ)
    (x : BootPlane) : mul u v (c ::ₘ s) t x =
      mul u (shift c v) s t x + mul (shift c u) v s t x := by
  simp [mul, shift, antidiagonal_cons, Multiset.map_map]

end ChartJet

variable {ε a b : ℝ} {K : ℕ} {u v : ChartJet}

private theorem chartJet_hasDerivAt_sum {κ : Type*} (m : Multiset κ) {f : κ → ℝ → ℝ} {f' : κ → ℝ}
    {t : ℝ} (h : ∀ i ∈ m, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun t ↦ (m.map fun i ↦ f i t).sum) (m.map f').sum t := by
  induction m using Multiset.induction_on with
  | empty => simpa using hasDerivAt_const t (0 : ℝ)
  | cons i m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (h i (mem_cons_self i m)).fun_add (ih fun k hk ↦ h k (mem_cons_of_mem hk))

private theorem chartJet_continuousOn_sum {κ X : Type*} [TopologicalSpace X] (m : Multiset κ)
    {f : κ → X → ℝ} {S : Set X} (h : ∀ i ∈ m, ContinuousOn (f i) S) :
    ContinuousOn (fun z ↦ (m.map fun i ↦ f i z).sum) S := by
  induction m using Multiset.induction_on with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ ↦ (0 : ℝ)) S)
  | cons i m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (h i (mem_cons_self i m)).add (ih fun k hk ↦ h k (mem_cons_of_mem hk))

/-- The two parts of a splitting have at most the total number of letters. -/
theorem card_le_of_mem_antidiagonal {α : Type*} {s : Multiset α} {p : Multiset α × Multiset α}
    (hp : p ∈ antidiagonal s) : card p.1 ≤ card s ∧ card p.2 ≤ card s ∧
      card p.1 + card p.2 = card s := by
  have h := congrArg card (mem_antidiagonal.mp hp)
  rw [card_add] at h
  omega

namespace IsChartJet

theorem mono (hu : IsChartJet ε a b K u) {K' : ℕ} (h : K' ≤ K) : IsChartJet ε a b K' u :=
  ⟨fun s hs ↦ hu.cont s (hs.trans h), fun s hs ↦ hu.time s (hs.trans_le h),
    fun s hs ↦ hu.space s (hs.trans_le h)⟩

theorem subinterval (hu : IsChartJet ε a b K u) {b' : ℝ} (h : b' ≤ b) : IsChartJet ε a b' K u :=
  ⟨fun s hs ↦ (hu.cont s hs).mono (prod_mono (Icc_subset_Icc_right h) le_rfl),
    fun s hs t ht ↦ hu.time s hs t (Ioo_subset_Ioo_right h ht),
    fun s hs t ht ↦ hu.space s hs t (Ioo_subset_Ioo_right h ht)⟩

theorem shift (hu : IsChartJet ε a b (K + 1) u) (c : ChartMixed) :
    IsChartJet ε a b K (u.shift c) := by
  refine ⟨fun s hs ↦ hu.cont _ (by rw [card_cons]; omega), fun s hs t ht x ↦ ?_,
    fun s hs t ht j r x ↦ ?_⟩
  · have h := hu.time (c ::ₘ s) (by rw [card_cons]; omega) t ht x
    rwa [Multiset.cons_swap] at h
  · have h := hu.space (c ::ₘ s) (by rw [card_cons]; omega) t ht j r x
    rwa [Multiset.cons_swap] at h

theorem add (hu : IsChartJet ε a b K u) (hv : IsChartJet ε a b K v) :
    IsChartJet ε a b K (fun s t x ↦ u s t x + v s t x) :=
  ⟨fun s hs ↦ (hu.cont s hs).add (hv.cont s hs),
    fun s hs t ht x ↦ ((hu.time s hs t ht x).fun_add (hv.time s hs t ht x)).congr_deriv (by ring),
    fun s hs t ht j r x ↦ (hu.space s hs t ht j r x).fun_add (hv.space s hs t ht j r x)⟩

theorem const_mul (hu : IsChartJet ε a b K u) (r : ℝ) :
    IsChartJet ε a b K (fun s t x ↦ r * u s t x) :=
  ⟨fun s hs ↦ (hu.cont s hs).const_mul r,
    fun s hs t ht x ↦ ((hu.time s hs t ht x).const_mul r).congr_deriv (by ring),
    fun s hs t ht j r' x ↦ (hu.space s hs t ht j r' x).const_mul r⟩

theorem zero : IsChartJet ε a b K (fun _ _ _ ↦ 0) :=
  ⟨fun _ _ ↦ continuousOn_const,
    fun _ _ t _ _ ↦ (hasDerivAt_const t (0 : ℝ)).congr_deriv (by ring),
    fun _ _ _ _ _ r _ ↦ hasDerivAt_const r (0 : ℝ)⟩

theorem sum {κ : Type*} (S : Finset κ) {f : κ → ChartJet}
    (hf : ∀ i ∈ S, IsChartJet ε a b K (f i)) :
    IsChartJet ε a b K (fun s t x ↦ ∑ i ∈ S, f i s t x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i S)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- The product of two jets is a jet. -/
theorem mul (hu : IsChartJet ε a b K u) (hv : IsChartJet ε a b K v) :
    IsChartJet ε a b K (ChartJet.mul u v) := by
  refine ⟨fun s hs ↦ ?_, fun s hs t ht x ↦ ?_, fun s hs t ht j r x ↦ ?_⟩
  · refine chartJet_continuousOn_sum (antidiagonal s)
      (f := fun p (z : ℝ × BootPlane) ↦ u p.1 z.1 z.2 * v p.2 z.1 z.2) fun p hp ↦ ?_
    obtain ⟨h₁, h₂, _⟩ := card_le_of_mem_antidiagonal hp
    exact (hu.cont _ (h₁.trans hs)).mul (hv.cont _ (h₂.trans hs))
  · have h := chartJet_hasDerivAt_sum (antidiagonal s)
      (f := fun p t ↦ u p.1 t x * v p.2 t x)
      (f' := fun p ↦ (ε ^ 2)⁻¹ * (u p.1 t x * v (none ::ₘ p.2) t x) +
        (ε ^ 2)⁻¹ * (u (none ::ₘ p.1) t x * v p.2 t x)) (t := t) fun p hp ↦ by
        obtain ⟨h₁, h₂, _⟩ := card_le_of_mem_antidiagonal hp
        exact ((hu.time _ (h₁.trans_lt hs) t ht x).fun_mul
          (hv.time _ (h₂.trans_lt hs) t ht x)).congr_deriv (by ring)
    refine h.congr_deriv ?_
    rw [ChartJet.mul_cons, Multiset.sum_map_add, Multiset.sum_map_mul_left,
      Multiset.sum_map_mul_left, mul_add]
    rfl
  · have h := chartJet_hasDerivAt_sum (antidiagonal s)
      (f := fun p r ↦ u p.1 t (x + bootCurve j r) * v p.2 t (x + bootCurve j r))
      (f' := fun p ↦ u p.1 t (x + bootCurve j r) * v (some j ::ₘ p.2) t (x + bootCurve j r) +
        u (some j ::ₘ p.1) t (x + bootCurve j r) * v p.2 t (x + bootCurve j r))
      (t := r) fun p hp ↦ by
        obtain ⟨h₁, h₂, _⟩ := card_le_of_mem_antidiagonal hp
        exact ((hu.space _ (h₁.trans_lt hs) t ht j r x).fun_mul
          (hv.space _ (h₂.trans_lt hs) t ht j r x)).congr_deriv (by ring)
    refine h.congr_deriv ?_
    rw [ChartJet.mul_cons, Multiset.sum_map_add]
    rfl

/-- The evolution variable is a jet of every order. -/
theorem clock (hε : ε ≠ 0) : IsChartJet ε a b K (ChartJet.clock ε) := by
  have hcons (c : ChartMixed) (s : Multiset ChartMixed) (hs : s ≠ 0) : c ::ₘ s ≠ {none} := by
    intro h
    have := congrArg card h
    rw [card_cons, Multiset.card_singleton] at this
    exact hs (card_eq_zero.mp (by omega))
  refine ⟨fun s _ ↦ ?_, fun s _ t _ x ↦ ?_, fun s _ t _ j r x ↦ ?_⟩
  · unfold ChartJet.clock
    split_ifs
    · exact continuous_fst.continuousOn
    · exact continuousOn_const
    · exact continuousOn_const
  · by_cases hs : s = 0
    · subst hs
      have h : (ε ^ 2)⁻¹ * ChartJet.clock ε (none ::ₘ 0) t x = 1 := by
        simp [ChartJet.clock, hε]
      rw [h]
      simpa only [ChartJet.clock, ite_true] using hasDerivAt_id' t
    · simp only [ChartJet.clock, hs, cons_ne_zero, hcons none s hs, ite_false, mul_zero]
      exact hasDerivAt_const t (if s = {none} then ε ^ 2 else 0)
  · by_cases hs : s = 0
    · subst hs
      have h : ChartJet.clock ε (some j ::ₘ 0) t (x + bootCurve j r) = 0 := by
        simp [ChartJet.clock]
      rw [h]
      simpa only [ChartJet.clock, ite_true] using hasDerivAt_const r t
    · simp only [ChartJet.clock, hs, cons_ne_zero, hcons (some j) s hs, ite_false]
      exact hasDerivAt_const r _

/-- An identity between jets on open moving disks may be differentiated. -/
theorem eq_zero_of_disk (hu : IsChartJet ε a b K u) (hε : ε ≠ 0) {H : ℝ → ℝ} {height : BootPlane → ℝ}
    (hH : ContinuousOn H (Icc a b)) (hh : Continuous height)
    (h₀ : ∀ t ∈ Ioo a b, ∀ x, H t < height x → u 0 t x = 0) :
    ∀ s : Multiset ChartMixed, card s ≤ K → ∀ t ∈ Ioo a b, ∀ x, H t < height x → u s t x = 0 := by
  intro s
  induction s using Multiset.induction_on with
  | empty => exact fun _ ↦ h₀
  | cons c s ih =>
    intro hs t ht x hx
    rw [card_cons] at hs
    have ih' := ih (by omega)
    rcases c with _ | j
    · have hd := hu.time s (by omega) t ht x
      have hev : (u s · x) =ᶠ[𝓝 t] fun _ ↦ 0 := by
        have hHt := (hH.continuousAt (Icc_mem_nhds ht.1 ht.2)).eventually_lt_const hx
        filter_upwards [hHt, Ioo_mem_nhds ht.1 ht.2] with r hr hr'
        exact ih' r hr' x hr
      have h := hd.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev)
      exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (pow_ne_zero 2 hε))
    · have hd := hu.space s (by omega) t ht j 0 x
      have hc : Continuous fun r ↦ height (x + bootCurve j r) :=
        hh.comp (continuous_const.add (continuous_bootCurve j))
      have hev : (fun r ↦ u s t (x + bootCurve j r)) =ᶠ[𝓝 0] fun _ ↦ 0 := by
        have hx' : H t < height (x + bootCurve j 0) := by rwa [bootCurve_zero, add_zero]
        filter_upwards [hc.continuousAt.eventually_const_lt hx'] with r hr
        exact ih' t ht _ hr
      have h := hd.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)
      rwa [bootCurve_zero, add_zero] at h

end IsChartJet

end NLW

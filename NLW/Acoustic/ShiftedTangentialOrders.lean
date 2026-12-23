module

public import NLW.Acoustic.ShiftedStrongSlots

import all NLW.Acoustic.ShiftedPeriodicEnergySpace

/-! # Higher tangential orders of the shifted periodic energy problem

`ShiftedCommutedTangential` proves the one-step equation
(`periodicEnergyForm_tangentialDerivative_eq`) and absorption estimate
(`sum_norm_tangentialDerivative_le`) for a first tangential derivative, and
`ShiftedStrongSlots` discharges the strong tangential slot hypothesis `hV`
for matched torus flows (`tendsto_periodicEnergyValue_differenceQuotient`).

This file iterates the construction to every tangential order `k`:

* `properSubsplits` lists the order-preserving splits `(β, γ)` of a word `α`
  with `β` nonempty; differentiating the equation `A u = s` along `α` via
  `periodicEnergyForm_slope_eq` yields the Leibniz equation
  `periodicEnergyForm_leibniz_eq`.
* Tangential integration by parts (`periodicEnergySlotSource_eq_radialization`)
  turns the tangential slots of the Leibniz source into a value source whose
  only top-order terms come from length-one splits `([j], γ)` of `α`
  (`norm_tangentialDeriv_leibniz_le`).
* Summing over all words of length `k` in `T`, the length-one splits count
  each word of length `k` exactly `k * T.card` times
  (`sum_tangentialWords_dropOneWords`), so the top-order terms are absorbed
  under `k * C * ε * (card (Option I) * T.card) < 1`
  (`sum_norm_tangentialOrder_top_le`).
* Strong induction on `k` yields the full order-`k` bound
  `sum_norm_tangentialOrder_le` with the explicit constant
  `tangentialOrderConst`, and
  `sum_norm_tangentialOrder_le_of_matchingDirections` discharges `hV` using
  `ShiftedStrongSlots`.

Note on the smallness condition: under the abstract paired inequality `h0`
alone, the `k` length-one splits of a word of length `k` contribute a factor
of `k` to the top-order absorption coefficient `k * C * ε * (card (Option I) *
T.card) < 1` (which coincides with the one-step condition at `k = 1`).
-/

public section

open Function MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal Topology

namespace NLW

noncomputable section

variable {I : Type*} [Fintype I] (d : I → (ℝ × ℝ) × Space) (R : ℝ)

local notation "V" => (periodicDirichletEnergy d R : Type _)
local notation "W" => PeriodicEnergySlots I R
local notation "S₂" => Lp ℝ 2 (periodicEnergyMeasure R)
local notation "S∞" => Lp ℝ ∞ (periodicEnergyMeasure R)
local notation "𝓜" => ContinuousLinearMap.holderL (B := ContinuousLinearMap.mul ℝ ℝ)
  (periodicEnergyMeasure R) ∞ 2 2

local instance shiftedTangentialOrdersInst1 : NormedAddCommGroup V := inferInstance
local instance shiftedTangentialOrdersInst2 : NormedSpace ℝ V := inferInstance
local instance shiftedTangentialOrdersInst3 : NormedAddCommGroup (V →L[ℝ] ℝ) := inferInstance
local instance shiftedTangentialOrdersInst4 : NormedSpace ℝ (V →L[ℝ] ℝ) := inferInstance

/-! ## Word combinatorics -/

/-- All words of length `k` with letters in `T`. -/
def tangentialWords [DecidableEq I] (T : Finset I) : ℕ → Finset (List I)
  | 0 => {[]}
  | k + 1 => T.biUnion fun j ↦ (tangentialWords T k).image (List.cons j)

omit [Fintype I] in
theorem mem_tangentialWords [DecidableEq I] (T : Finset I) {k : ℕ} {α : List I} :
    α ∈ tangentialWords T k ↔ α.length = k ∧ ∀ j ∈ α, j ∈ T := by
  induction k generalizing α with
  | zero =>
    simp only [tangentialWords, Finset.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl
      exact ⟨rfl, by simp⟩
    · exact fun h ↦ h.1
  | succ k ih =>
    simp only [tangentialWords, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨j, hj, β, hβ, rfl⟩
      obtain ⟨hlen, hmem⟩ := ih.mp hβ
      refine ⟨by simp [hlen], fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hj
      · exact hmem x hx
    · rintro ⟨hlen, hmem⟩
      cases α with
      | nil => simp at hlen
      | cons j β =>
        refine ⟨j, hmem j (List.mem_cons_self ..), β, ih.mpr ⟨?_, ?_⟩, rfl⟩
        · simpa using hlen
        · exact fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx)

omit [Fintype I] in
theorem card_tangentialWords [DecidableEq I] (T : Finset I) (k : ℕ) :
    (tangentialWords T k).card = T.card ^ k := by
  induction k with
  | zero => simp [tangentialWords]
  | succ k ih =>
    simp only [tangentialWords]
    rw [Finset.card_biUnion]
    · simp only [Finset.card_image_of_injective _ (List.cons_injective), ih,
        Finset.sum_const, smul_eq_mul, pow_succ']
    · intro j₁ _ j₂ _ hne
      refine Finset.disjoint_left.mpr fun α h₁ h₂ ↦ hne ?_
      rcases Finset.mem_image.mp h₁ with ⟨β₁, _, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨β₂, _, heq⟩
      exact (List.cons.inj heq).1.symm

omit [Fintype I] in
theorem sum_tangentialWords_succ [DecidableEq I] (T : Finset I) (k : ℕ) (f : List I → ℝ) :
    ∑ α ∈ tangentialWords T (k + 1), f α =
      ∑ j ∈ T, ∑ β ∈ tangentialWords T k, f (j :: β) := by
  simp only [tangentialWords]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact Finset.sum_image fun _ _ _ _ h ↦ (List.cons.inj h).2
  · intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun α h₁ h₂ ↦ hne ?_
    rcases Finset.mem_image.mp h₁ with ⟨β₁, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨β₂, _, heq⟩
    exact (List.cons.inj heq).1.symm

/-- All ways to split a word `α` into two order-preserving subwords `(β, γ)`
with `β` nonempty. When differentiating `A u` along `α`, `β` hits `A` and
`γ` hits `u`. -/
def properSubsplits : List I → List (List I × List I)
  | [] => []
  | j :: α =>
    ([j], α) :: (properSubsplits α).flatMap fun p ↦ [(j :: p.1, p.2), (p.1, j :: p.2)]

/-- All ways to remove one letter from a word `α`, returning `(letter, rest)`. -/
def dropOneWords : List I → List (I × List I)
  | [] => []
  | j :: α => (j, α) :: (dropOneWords α).map fun p ↦ (p.1, j :: p.2)

omit [Fintype I] in
theorem length_properSubsplits_add_one (α : List I) :
    (properSubsplits α).length + 1 = 2 ^ α.length := by
  induction α with
  | nil => simp [properSubsplits]
  | cons j α ih =>
    have hflat : ((properSubsplits α).flatMap fun p ↦
        [(j :: p.1, p.2), (p.1, j :: p.2)]).length = 2 * (properSubsplits α).length := by
      induction properSubsplits α with
      | nil => simp
      | cons p l ihl => simp [ihl]; ring
    simp only [properSubsplits, List.length_cons, hflat, pow_succ]
    omega

omit [Fintype I] in
theorem mem_properSubsplits_spec {α : List I} {p : List I × List I}
    (hp : p ∈ properSubsplits α) :
    1 ≤ p.1.length ∧ p.1.length + p.2.length = α.length ∧
      (∀ x ∈ p.1, x ∈ α) ∧ (∀ x ∈ p.2, x ∈ α) := by
  induction α generalizing p with
  | nil => simp [properSubsplits] at hp
  | cons j α ih =>
    simp only [properSubsplits, List.mem_cons, List.mem_flatMap] at hp
    rcases hp with rfl | ⟨q, hq, rfl | rfl | hnil⟩
    · refine ⟨by simp, by simp; omega, fun x hx ↦ ?_, fun x hx ↦ List.mem_cons_of_mem _ hx⟩
      rcases List.mem_singleton.mp hx with rfl
      exact List.mem_cons_self ..
    · obtain ⟨h1, hlen, hm1, hm2⟩ := ih hq
      refine ⟨by simp, by simp; omega, fun x hx ↦ ?_, fun x hx ↦ List.mem_cons_of_mem _ (hm2 x hx)⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (hm1 x hx)
    · obtain ⟨h1, hlen, hm1, hm2⟩ := ih hq
      refine ⟨h1, by simp; omega, fun x hx ↦ List.mem_cons_of_mem _ (hm1 x hx), fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (hm2 x hx)
    · simp at hnil

omit [Fintype I] in
theorem properSubsplits_filter_length_one (α : List I) :
    (properSubsplits α).filter (fun p ↦ decide (p.1.length = 1)) =
      (dropOneWords α).map fun p ↦ ([p.1], p.2) := by
  induction α with
  | nil => simp [properSubsplits, dropOneWords]
  | cons j α ih =>
    have hflat : ((properSubsplits α).flatMap fun p ↦
        [(j :: p.1, p.2), (p.1, j :: p.2)]).filter (fun p ↦ decide (p.1.length = 1)) =
        ((properSubsplits α).filter (fun p ↦ decide (p.1.length = 1))).map
          fun p ↦ (p.1, j :: p.2) := by
      have hgen : ∀ l : List (List I × List I), (∀ p ∈ l, 1 ≤ p.1.length) →
          (l.flatMap fun p ↦ [(j :: p.1, p.2), (p.1, j :: p.2)]).filter
            (fun p ↦ decide (p.1.length = 1)) =
            (l.filter (fun p ↦ decide (p.1.length = 1))).map fun p ↦ (p.1, j :: p.2) := by
        intro l hl
        induction l with
        | nil => simp
        | cons p l ihl =>
          have hp1 : 1 ≤ p.1.length := hl p (List.mem_cons_self ..)
          have hne : (j :: p.1).length ≠ 1 := by
            intro h
            simp only [List.length_cons] at h
            omega
          have htail := ihl fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)
          simp only [List.flatMap_cons, List.filter_append, List.filter_cons, hne, decide_false,
            Bool.false_eq_true, ↓reduceIte, List.filter_nil, htail]
          by_cases hlen : p.1.length = 1
          · simp [hlen]
          · simp [hlen]
      exact hgen (properSubsplits α) fun p hp ↦ (mem_properSubsplits_spec hp).1
    simp only [properSubsplits, dropOneWords, List.filter_cons, List.length_singleton,
      decide_true, ↓reduceIte, List.map_cons, List.map_map, hflat, ih]
    rfl

omit [Fintype I] in
theorem mem_dropOneWords_spec {α : List I} {p : I × List I} (hp : p ∈ dropOneWords α) :
    p.1 ∈ α ∧ p.2.length + 1 = α.length ∧ ∀ x ∈ p.2, x ∈ α := by
  induction α generalizing p with
  | nil => simp [dropOneWords] at hp
  | cons j α ih =>
    simp only [dropOneWords, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨q, hq, rfl⟩
    · exact ⟨List.mem_cons_self .., by simp, fun x hx ↦ List.mem_cons_of_mem _ hx⟩
    · obtain ⟨h1, hlen, h2⟩ := ih hq
      refine ⟨List.mem_cons_of_mem _ h1, by simp; omega, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (h2 x hx)

omit [Fintype I] in
theorem sum_tangentialWords_dropOneWords [DecidableEq I] (T : Finset I) (g : List I → ℝ)
    (k : ℕ) :
    ∑ α ∈ tangentialWords T (k + 1), ((dropOneWords α).map fun p ↦ g p.2).sum =
      ((k + 1 : ℕ) : ℝ) * (T.card : ℝ) * ∑ γ ∈ tangentialWords T k, g γ := by
  induction k generalizing g with
  | zero =>
    rw [sum_tangentialWords_succ]
    simp only [tangentialWords, Finset.sum_singleton, dropOneWords, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, Finset.sum_const, nsmul_eq_mul]
    ring
  | succ k ih =>
    rw [sum_tangentialWords_succ]
    have hsplit : ∀ j ∈ T, ∑ β ∈ tangentialWords T (k + 1),
        ((dropOneWords (j :: β)).map fun p ↦ g p.2).sum =
        (∑ β ∈ tangentialWords T (k + 1), g β) +
          ((k + 1 : ℕ) : ℝ) * (T.card : ℝ) *
            ∑ γ ∈ tangentialWords T k, g (j :: γ) := by
      intro j _
      have hterm : ∀ β : List I,
          ((dropOneWords (j :: β)).map fun p ↦ g p.2).sum =
            g β + ((dropOneWords β).map fun p ↦ g (j :: p.2)).sum := by
        intro β
        simp [dropOneWords, List.map_map, Function.comp_def]
      simp only [hterm, Finset.sum_add_distrib]
      rw [ih (fun γ ↦ g (j :: γ))]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← sum_tangentialWords_succ]
    push_cast
    ring

private theorem list_sum_flatMap_pair {α β : Type*} [AddCommMonoid β] (l : List α)
    (f g : α → β) :
    (l.flatMap fun a ↦ [f a, g a]).sum = (l.map fun a ↦ f a + g a).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, add_assoc]

private theorem norm_list_sum_le {E : Type*} [SeminormedAddCommGroup E] (l : List E) :
    ‖l.sum‖ ≤ (l.map norm).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

private theorem list_sum_filter_split {α : Type*} (l : List α) (p : α → Bool) (f : α → ℝ) :
    (l.map f).sum = ((l.filter p).map f).sum + ((l.filter fun a ↦ !p a).map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases hp : p a <;> simp [hp, ih] <;> ring

private theorem list_sum_le_length_mul {α : Type*} (l : List α) (f : α → ℝ) {M : ℝ}
    (hf : ∀ a ∈ l, f a ≤ M) :
    (l.map f).sum ≤ (l.length : ℝ) * M := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hf a (List.mem_cons_self ..)
    have hl := ih fun b hb ↦ hf b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-! ## Leibniz expansion of higher tangential derivatives -/

private theorem tendsto_slots_of_apply {α : Type*} {l : Filter α} {f : α → W} {x : W}
    (h : ∀ m : Option I, Tendsto (fun a ↦ f a m) l (𝓝 (x m))) :
    Tendsto f l (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun a ↦ ∑ m : Option I, ‖f a m - x m‖ ^ 2) l (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Option I)) fun m _ ↦
      (tendsto_iff_norm_sub_tendsto_zero.mp (h m)).pow 2
    simpa only [zero_pow two_ne_zero, Finset.sum_const_zero] using this
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun a ↦ ?_
  simp only [Function.comp_apply]
  have he : ∑ m : Option I, ‖f a m - x m‖ ^ 2 = ‖f a - x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    rfl
  rw [he]
  exact Real.sqrt_sq (norm_nonneg _)

/-- The Leibniz flux sum of a word `α`: the sum of
`periodicEnergyFlux R (A' β) (u' γ).val` over all proper subsplits `(β, γ)`
of `α` (`β` nonempty). -/
@[expose] def periodicEnergyLeibnizFlux (A' : List I → PeriodicEnergyCoefficients I R)
    (u' : List I → V) (α : List I) : W :=
  ((properSubsplits α).map fun p ↦ periodicEnergyFlux R (A' p.1) (u' p.2).val).sum

/-- The Leibniz source of a word `α`. -/
@[expose] def periodicEnergyLeibnizSource (A' : List I → PeriodicEnergyCoefficients I R)
    (u' : List I → V) (s' : List I → W) (α : List I) : W :=
  s' α - periodicEnergyLeibnizFlux d R A' u' α

private theorem tendsto_slope_flux (φ : ℝ →+ OuterTorus)
    (D D' : PeriodicEnergyCoefficients I R) {x x' : V}
    (hD : ∀ i m : Option I, Tendsto (fun t : ℝ ↦ t⁻¹ •
      (periodicEnergyEntryTranslate R (φ t) (D i m) - D i m)) (𝓝[≠] 0) (𝓝 (D' i m)))
    (hx : Tendsto (fun t : ℝ ↦ t⁻¹ • (periodicDirichletTranslate d R (φ t) x - x))
      (𝓝[≠] 0) (𝓝 x')) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (periodicEnergySlotTranslate R (φ t)
        (periodicEnergyFlux R D x.val) - periodicEnergyFlux R D x.val)) (𝓝[≠] 0)
      (𝓝 (periodicEnergyFlux R D' x.val + periodicEnergyFlux R D x'.val)) := by
  refine tendsto_slots_of_apply R fun m ↦ ?_
  have h := tendsto_slope_flux_slot R φ D (fun i ↦ D' i m) m
    (fun i ↦ hD i m) (tendsto_slope_slot d R φ hx)
  have hlim : (∑ i : Option I, (𝓜 (D' i m) (x.val i) + 𝓜 (D i m) (x'.val i))) =
      (periodicEnergyFlux R D' x.val + periodicEnergyFlux R D x'.val) m := by
    rw [PiLp.add_apply, periodicEnergyFlux_apply, periodicEnergyFlux_apply,
      ← Finset.sum_add_distrib]
  rw [hlim] at h
  exact h

private theorem tendsto_slope_leibnizFlux (θ : I → ℝ →+ OuterTorus)
    (A' : List I → PeriodicEnergyCoefficients I R) (u' : List I → V)
    (j : I) (α : List I)
    (hA : ∀ p ∈ properSubsplits α, ∀ i m : Option I,
      Tendsto (fun t : ℝ ↦ t⁻¹ •
        (periodicEnergyEntryTranslate R (θ j t) (A' p.1 i m) - A' p.1 i m))
        (𝓝[≠] 0) (𝓝 (A' (j :: p.1) i m)))
    (hu : ∀ p ∈ properSubsplits α,
      Tendsto (fun t : ℝ ↦ t⁻¹ • (periodicDirichletTranslate d R (θ j t) (u' p.2) - u' p.2))
        (𝓝[≠] 0) (𝓝 (u' (j :: p.2)))) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (periodicEnergySlotTranslate R (θ j t)
        (periodicEnergyLeibnizFlux d R A' u' α) - periodicEnergyLeibnizFlux d R A' u' α))
      (𝓝[≠] 0)
      (𝓝 (((properSubsplits α).map fun p ↦
        periodicEnergyFlux R (A' (j :: p.1)) (u' p.2).val +
          periodicEnergyFlux R (A' p.1) (u' (j :: p.2)).val).sum)) := by
  unfold periodicEnergyLeibnizFlux
  have hgen : ∀ l : List (List I × List I),
      (∀ p ∈ l, ∀ i m : Option I, Tendsto (fun t : ℝ ↦ t⁻¹ •
        (periodicEnergyEntryTranslate R (θ j t) (A' p.1 i m) - A' p.1 i m))
        (𝓝[≠] 0) (𝓝 (A' (j :: p.1) i m))) →
      (∀ p ∈ l, Tendsto (fun t : ℝ ↦ t⁻¹ •
        (periodicDirichletTranslate d R (θ j t) (u' p.2) - u' p.2))
        (𝓝[≠] 0) (𝓝 (u' (j :: p.2)))) →
      Tendsto (fun t : ℝ ↦ t⁻¹ • (periodicEnergySlotTranslate R (θ j t)
          ((l.map fun p ↦ periodicEnergyFlux R (A' p.1) (u' p.2).val).sum) -
          (l.map fun p ↦ periodicEnergyFlux R (A' p.1) (u' p.2).val).sum))
        (𝓝[≠] 0)
        (𝓝 ((l.map fun p ↦
          periodicEnergyFlux R (A' (j :: p.1)) (u' p.2).val +
            periodicEnergyFlux R (A' p.1) (u' (j :: p.2)).val).sum)) := by
    intro l hAl hul
    induction l with
    | nil =>
      refine tendsto_const_nhds.congr fun t ↦ ?_
      simp
    | cons p l ih =>
      have h1 := tendsto_slope_flux d R (θ j) (A' p.1) (A' (j :: p.1))
        (hAl p (List.mem_cons_self ..)) (hul p (List.mem_cons_self ..))
      have h2 := ih (fun q hq ↦ hAl q (List.mem_cons_of_mem _ hq))
        (fun q hq ↦ hul q (List.mem_cons_of_mem _ hq))
      refine (h1.add h2).congr fun t ↦ ?_
      simp only [List.map_cons, List.sum_cons, map_add, smul_add, smul_sub]
      abel
  exact hgen (properSubsplits α) hA hu

/-- **Leibniz equation at every tangential order** (Section 5.5). Differentiating
`periodicEnergyForm d R A u = periodicEnergySlotSource d R s` along any word `α` in `T` yields an
equation of the same form whose source is `periodicEnergyLeibnizSource`. -/
theorem periodicEnergyForm_leibniz_eq [DecidableEq I]
    (A : PeriodicEnergyCoefficients I R) (θ : I → ℝ →+ OuterTorus) (T : Finset I)
    (A' : List I → PeriodicEnergyCoefficients I R) (u' : List I → V) (s' : List I → W)
    {k : ℕ}
    (hu0 : periodicEnergyForm d R A (u' []) = periodicEnergySlotSource d R (s' []))
    (hA₁ : ∀ j ∈ T, Tendsto (fun t : ℝ ↦ t⁻¹ •
      (periodicEnergyCoefficientTranslate R (θ j t) A - A)) (𝓝[≠] 0) (𝓝 (A' [j])))
    (hA_entry : ∀ β : List I, 1 ≤ β.length → β.length ≤ k → (∀ l ∈ β, l ∈ T) →
      ∀ j ∈ T, ∀ i m : Option I, Tendsto (fun t : ℝ ↦ t⁻¹ •
        (periodicEnergyEntryTranslate R (θ j t) (A' β i m) - A' β i m))
        (𝓝[≠] 0) (𝓝 (A' (j :: β) i m)))
    (hu' : ∀ β : List I, β.length < k → (∀ l ∈ β, l ∈ T) → ∀ j ∈ T,
      Tendsto (fun t : ℝ ↦ t⁻¹ • (periodicDirichletTranslate d R (θ j t) (u' β) - u' β))
        (𝓝[≠] 0) (𝓝 (u' (j :: β))))
    (hs' : ∀ β : List I, β.length < k → (∀ l ∈ β, l ∈ T) → ∀ j ∈ T,
      Tendsto (fun t : ℝ ↦ t⁻¹ • (periodicEnergySlotTranslate R (θ j t) (s' β) - s' β))
        (𝓝[≠] 0) (𝓝 (s' (j :: β))))
    {α : List I} (hlen : α.length ≤ k) (hmem : ∀ l ∈ α, l ∈ T) :
    periodicEnergyForm d R A (u' α) =
      periodicEnergySlotSource d R (periodicEnergyLeibnizSource d R A' u' s' α) := by
  induction α with
  | nil =>
    simpa [periodicEnergyLeibnizSource, periodicEnergyLeibnizFlux, properSubsplits] using hu0
  | cons j α ih =>
    have hj : j ∈ T := hmem j (List.mem_cons_self ..)
    have hα_len : α.length < k := by simp at hlen; omega
    have hα_mem : ∀ l ∈ α, l ∈ T := fun l hl ↦ hmem l (List.mem_cons_of_mem _ hl)
    have heq := ih (le_of_lt hα_len) hα_mem
    have hflux := tendsto_slope_leibnizFlux d R θ A' u' j α
      (fun p hp i m ↦ by
        obtain ⟨hp1, hplen, hpm1, _⟩ := mem_properSubsplits_spec hp
        exact hA_entry p.1 hp1 (by omega) (fun l hl ↦ hα_mem l (hpm1 l hl)) j hj i m)
      (fun p hp ↦ by
        obtain ⟨hp1, hplen, _, hpm2⟩ := mem_properSubsplits_spec hp
        exact hu' p.2 (by omega) (fun l hl ↦ hα_mem l (hpm2 l hl)) j hj)
    have hsrc : Tendsto (fun t : ℝ ↦ t⁻¹ • (periodicEnergySlotTranslate R (θ j t)
          (periodicEnergyLeibnizSource d R A' u' s' α) -
          periodicEnergyLeibnizSource d R A' u' s' α))
        (𝓝[≠] 0)
        (𝓝 (s' (j :: α) - ((properSubsplits α).map fun p ↦
          periodicEnergyFlux R (A' (j :: p.1)) (u' p.2).val +
            periodicEnergyFlux R (A' p.1) (u' (j :: p.2)).val).sum)) := by
      refine ((hs' α hα_len hα_mem j hj).sub hflux).congr fun t ↦ ?_
      simp only [periodicEnergyLeibnizSource, map_sub, smul_sub]
      abel
    have hslope := periodicEnergyForm_slope_eq d R A (θ j) heq
      (hu' α hα_len hα_mem j hj) hsrc (hA₁ j hj)
    rw [hslope]
    congr 1
    simp only [periodicEnergyLeibnizSource, periodicEnergyLeibnizFlux, properSubsplits,
      List.map_cons, List.sum_cons, List.map_flatMap, List.map_nil]
    have hpair : ((properSubsplits α).flatMap fun p ↦
        [periodicEnergyFlux R (A' (j :: p.1)) (u' p.2).val,
          periodicEnergyFlux R (A' p.1) (u' (j :: p.2)).val]).sum =
        ((properSubsplits α).map fun p ↦
          periodicEnergyFlux R (A' (j :: p.1)) (u' p.2).val +
            periodicEnergyFlux R (A' p.1) (u' (j :: p.2)).val).sum :=
      list_sum_flatMap_pair _ _ _
    rw [hpair]
    abel

private theorem s'_tangential_eq_zero
    (θ : I → ℝ →+ OuterTorus) (T : Finset I) (s' : List I → W) {k : ℕ}
    (hs0 : ∀ m ∈ T, s' [] (some m) = 0)
    (hs' : ∀ β : List I, β.length < k → (∀ l ∈ β, l ∈ T) → ∀ j ∈ T,
      Tendsto (fun t : ℝ ↦ t⁻¹ • (periodicEnergySlotTranslate R (θ j t) (s' β) - s' β))
        (𝓝[≠] 0) (𝓝 (s' (j :: β))))
    {α : List I} (hlen : α.length ≤ k) (hmem : ∀ l ∈ α, l ∈ T) :
    ∀ m ∈ T, s' α (some m) = 0 := by
  induction α with
  | nil => exact hs0
  | cons j α ih =>
    have hj : j ∈ T := hmem j (List.mem_cons_self ..)
    have hα_len : α.length < k := by simp at hlen; omega
    have hα_mem : ∀ l ∈ α, l ∈ T := fun l hl ↦ hmem l (List.mem_cons_of_mem _ hl)
    intro m hm
    exact slope_slot_eq_zero R (θ j) (hs' α hα_len hα_mem j hj)
      (ih (le_of_lt hα_len) hα_mem m hm)

/-! ## Pointwise and summed order-`k` bounds -/

/-- Pointwise bound on `‖u' α‖` obtained by applying tangential integration by
parts (`periodicEnergySlotSource_eq_radialization`) and the radial paired
inequality `h0` to the Leibniz equation of `u' α`. -/
theorem norm_tangentialDeriv_leibniz_le [DecidableEq I]
    (A : PeriodicEnergyCoefficients I R) (θ : I → ℝ →+ OuterTorus) (T : Finset I)
    {C : ℝ} (hC : 0 ≤ C)
    (h0 : ∀ (w : V) (σ : W), (∀ m ∈ T, σ (some m) = 0) →
      periodicEnergyForm d R A w = periodicEnergySlotSource d R σ → ‖w‖ ≤ C * ‖σ‖)
    (hV : ∀ m ∈ T, ∀ v : V, Tendsto (fun t : ℝ ↦ t⁻¹ •
      (periodicEnergySourceTranslate R (θ m t) (v.val none) - v.val none)) (𝓝[≠] 0)
        (𝓝 (v.val (some m))))
    (A' : List I → PeriodicEnergyCoefficients I R) (u' : List I → V) (s' : List I → W)
    {k : ℕ}
    (hu0 : periodicEnergyForm d R A (u' []) = periodicEnergySlotSource d R (s' []))
    (hs0 : ∀ m ∈ T, s' [] (some m) = 0)
    (hA₁ : ∀ j ∈ T, Tendsto (fun t : ℝ ↦ t⁻¹ •
      (periodicEnergyCoefficientTranslate R (θ j t) A - A)) (𝓝[≠] 0) (𝓝 (A' [j])))
    (hA_entry : ∀ β : List I, 1 ≤ β.length → β.length ≤ k → (∀ l ∈ β, l ∈ T) →
      ∀ j ∈ T, ∀ i m : Option I, Tendsto (fun t : ℝ ↦ t⁻¹ •
        (periodicEnergyEntryTranslate R (θ j t) (A' β i m) - A' β i m))
        (𝓝[≠] 0) (𝓝 (A' (j :: β) i m)))
    (hu' : ∀ β : List I, β.length < k → (∀ l ∈ β, l ∈ T) → ∀ j ∈ T,
      Tendsto (fun t : ℝ ↦ t⁻¹ • (periodicDirichletTranslate d R (θ j t) (u' β) - u' β))
        (𝓝[≠] 0) (𝓝 (u' (j :: β))))
    (hs' : ∀ β : List I, β.length < k → (∀ l ∈ β, l ∈ T) → ∀ j ∈ T,
      Tendsto (fun t : ℝ ↦ t⁻¹ • (periodicEnergySlotTranslate R (θ j t) (s' β) - s' β))
        (𝓝[≠] 0) (𝓝 (s' (j :: β))))
    {α : List I} (hlen : α.length ≤ k) (hmem : ∀ l ∈ α, l ∈ T) :
    ‖u' α‖ ≤ C * (‖s' α‖ + ‖periodicEnergyLeibnizFlux d R A' u' α‖ +
      ∑ m ∈ T, ((properSubsplits α).map fun p ↦
        ∑ i : Option I, (‖A' (m :: p.1) i (some m)‖ * ‖u' p.2‖ +
          ‖A' p.1 i (some m)‖ * ‖u' (m :: p.2)‖)).sum) := by
  have heq := periodicEnergyForm_leibniz_eq d R A θ T A' u' s' hu0 hA₁ hA_entry hu' hs' hlen hmem
  have hsz := s'_tangential_eq_zero R θ T s' hs0 hs' hlen hmem
  let Dσ : I → S₂ := fun m ↦ -((properSubsplits α).map fun p ↦
    ∑ i : Option I, (𝓜 (A' (m :: p.1) i (some m)) ((u' p.2).val i) +
      𝓜 (A' p.1 i (some m)) ((u' (m :: p.2)).val i))).sum
  have hσ : ∀ m ∈ T, Tendsto (fun t : ℝ ↦ t⁻¹ • (periodicEnergySourceTranslate R (θ m t)
      (periodicEnergyLeibnizSource d R A' u' s' α (some m)) -
        periodicEnergyLeibnizSource d R A' u' s' α (some m))) (𝓝[≠] 0) (𝓝 (Dσ m)) := by
    intro m hm
    have hgen : ∀ l : List (List I × List I),
        (∀ p ∈ l, ∀ i : Option I, Tendsto (fun t : ℝ ↦ t⁻¹ •
          (periodicEnergyEntryTranslate R (θ m t) (A' p.1 i (some m)) - A' p.1 i (some m)))
          (𝓝[≠] 0) (𝓝 (A' (m :: p.1) i (some m)))) →
        (∀ p ∈ l, ∀ i : Option I, Tendsto (fun t : ℝ ↦ t⁻¹ •
          (periodicEnergySourceTranslate R (θ m t) ((u' p.2).val i) - (u' p.2).val i))
          (𝓝[≠] 0) (𝓝 ((u' (m :: p.2)).val i))) →
        Tendsto (fun t : ℝ ↦ t⁻¹ • (periodicEnergySourceTranslate R (θ m t)
            ((l.map fun p ↦ periodicEnergyFlux R (A' p.1) (u' p.2).val (some m)).sum) -
            (l.map fun p ↦ periodicEnergyFlux R (A' p.1) (u' p.2).val (some m)).sum))
          (𝓝[≠] 0)
          (𝓝 ((l.map fun p ↦ ∑ i : Option I,
            (𝓜 (A' (m :: p.1) i (some m)) ((u' p.2).val i) +
              𝓜 (A' p.1 i (some m)) ((u' (m :: p.2)).val i))).sum)) := by
      intro l hAl hul
      induction l with
      | nil =>
        refine tendsto_const_nhds.congr fun t ↦ ?_
        simp
      | cons p l ih =>
        have h1 := tendsto_slope_flux_slot R (θ m) (A' p.1) (fun i ↦ A' (m :: p.1) i (some m))
          (some m) (hAl p (List.mem_cons_self ..)) (hul p (List.mem_cons_self ..))
        have h2 := ih (fun q hq ↦ hAl q (List.mem_cons_of_mem _ hq))
          (fun q hq ↦ hul q (List.mem_cons_of_mem _ hq))
        refine (h1.add h2).congr fun t ↦ ?_
        simp only [List.map_cons, List.sum_cons, map_add, smul_add, smul_sub]
        abel
    have hsum := hgen (properSubsplits α)
      (fun p hp i ↦ by
        obtain ⟨hp1, hplen, hpm1, _⟩ := mem_properSubsplits_spec hp
        exact hA_entry p.1 hp1 (by omega) (fun l hl ↦ hmem l (hpm1 l hl)) m hm i (some m))
      (fun p hp i ↦ by
        obtain ⟨hp1, hplen, _, hpm2⟩ := mem_properSubsplits_spec hp
        exact tendsto_slope_slot d R (θ m)
          (hu' p.2 (by omega) (fun l hl ↦ hmem l (hpm2 l hl)) m hm) i)
    have hslot : ∀ (l : List W), l.sum (some m) = (l.map fun w ↦ w (some m)).sum := by
      intro l
      induction l with
      | nil => rfl
      | cons w l ih => simp [ih]
    refine hsum.neg.congr fun t ↦ ?_
    simp only [periodicEnergyLeibnizSource, periodicEnergyLeibnizFlux, PiLp.sub_apply,
      hsz m hm, zero_sub, hslot, List.map_map, Function.comp_def, map_neg, smul_sub, smul_neg]
    abel
  rw [periodicEnergySlotSource_eq_radialization d R θ T hV _ Dσ hσ] at heq
  have hrad : ∀ m ∈ T, (periodicEnergyRadialPart R T (periodicEnergyLeibnizSource d R A' u' s' α) +
      periodicEnergyValuePart (I := I) R (-∑ j ∈ T, Dσ j)) (some m) = 0 := by
    intro m hm
    rw [PiLp.add_apply, periodicEnergyRadialPart_some R T _ hm, periodicEnergyValuePart_some,
      add_zero]
  refine (h0 _ _ hrad heq).trans (mul_le_mul_of_nonneg_left ?_ hC)
  have hval : ‖-∑ m ∈ T, Dσ m‖ ≤ ∑ m ∈ T, ((properSubsplits α).map fun p ↦
      ∑ i : Option I, (‖A' (m :: p.1) i (some m)‖ * ‖u' p.2‖ +
        ‖A' p.1 i (some m)‖ * ‖u' (m :: p.2)‖)).sum := by
    have hneg : -∑ m ∈ T, Dσ m = ∑ m ∈ T, ((properSubsplits α).map fun p ↦
        ∑ i : Option I, (𝓜 (A' (m :: p.1) i (some m)) ((u' p.2).val i) +
          𝓜 (A' p.1 i (some m)) ((u' (m :: p.2)).val i))).sum := by
      simp only [Dσ, Finset.sum_neg_distrib, neg_neg]
    rw [hneg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    refine (norm_list_sum_le _).trans ?_
    simp only [List.map_map, Function.comp_def]
    have hle : ∀ l : List (List I × List I),
        (l.map fun p ↦ ‖∑ i : Option I, (𝓜 (A' (m :: p.1) i (some m)) ((u' p.2).val i) +
          𝓜 (A' p.1 i (some m)) ((u' (m :: p.2)).val i))‖).sum ≤
        (l.map fun p ↦ ∑ i : Option I, (‖A' (m :: p.1) i (some m)‖ * ‖u' p.2‖ +
          ‖A' p.1 i (some m)‖ * ‖u' (m :: p.2)‖)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons p l ih =>
        simp only [List.map_cons, List.sum_cons]
        refine add_le_add ?_ ih
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · exact (norm_periodicEnergyMul_le R _ _).trans (mul_le_mul_of_nonneg_left
            (norm_periodicDirichletEnergy_slot_le d R (u' p.2) i) (norm_nonneg _))
        · exact (norm_periodicEnergyMul_le R _ _).trans (mul_le_mul_of_nonneg_left
            (norm_periodicDirichletEnergy_slot_le d R (u' (m :: p.2)) i) (norm_nonneg _))
    exact hle (properSubsplits α)
  calc ‖periodicEnergyRadialPart R T (periodicEnergyLeibnizSource d R A' u' s' α) +
        periodicEnergyValuePart (I := I) R (-∑ m ∈ T, Dσ m)‖
      ≤ ‖periodicEnergyRadialPart R T (periodicEnergyLeibnizSource d R A' u' s' α)‖ +
          ‖periodicEnergyValuePart (I := I) R (-∑ m ∈ T, Dσ m)‖ := norm_add_le _ _
    _ ≤ ‖periodicEnergyLeibnizSource d R A' u' s' α‖ + ‖-∑ m ∈ T, Dσ m‖ :=
        add_le_add (norm_periodicEnergyRadialPart_le R T _) (norm_periodicEnergyValuePart_le R _)
    _ ≤ (‖s' α‖ + ‖periodicEnergyLeibnizFlux d R A' u' α‖) +
          ∑ m ∈ T, ((properSubsplits α).map fun p ↦
            ∑ i : Option I, (‖A' (m :: p.1) i (some m)‖ * ‖u' p.2‖ +
              ‖A' p.1 i (some m)‖ * ‖u' (m :: p.2)‖)).sum :=
        add_le_add (norm_sub_le _ _) hval

private theorem norm_le_sum_range_tangentialWords [DecidableEq I] (T : Finset I)
    (u' : List I → V) {γ : List I} {k : ℕ} (hγ : γ.length < k) (hmem : ∀ l ∈ γ, l ∈ T) :
    ‖u' γ‖ ≤ ∑ r ∈ Finset.range k, ∑ δ ∈ tangentialWords T r, ‖u' δ‖ := by
  have h1 : ‖u' γ‖ ≤ ∑ δ ∈ tangentialWords T γ.length, ‖u' δ‖ :=
    Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) ((mem_tangentialWords T).mpr ⟨rfl, hmem⟩)
  exact h1.trans (Finset.single_le_sum
    (f := fun r ↦ ∑ δ ∈ tangentialWords T r, ‖u' δ‖)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hγ))

/-- **One-level absorption estimate at tangential order `k = m + 1`** (Section 5.5; Theorem 3(ii)).
Summing `norm_tangentialDeriv_leibniz_le` over all words of length `m + 1` in `T`, the top-order
terms come from the `(m + 1)` length-one splits of each word and are absorbed under `(m + 1) * C * ε
* (card (Option I) * T.card) < 1`. -/
theorem sum_norm_tangentialOrder_top_le [DecidableEq I]
    (A : PeriodicEnergyCoefficients I R) (θ : I → ℝ →+ OuterTorus) (T : Finset I)
    {C ε B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (h0 : ∀ (w : V) (σ : W), (∀ m ∈ T, σ (some m) = 0) →
      periodicEnergyForm d R A w = periodicEnergySlotSource d R σ → ‖w‖ ≤ C * ‖σ‖)
    (hV : ∀ m ∈ T, ∀ v : V, Tendsto (fun t : ℝ ↦ t⁻¹ •
      (periodicEnergySourceTranslate R (θ m t) (v.val none) - v.val none)) (𝓝[≠] 0)
        (𝓝 (v.val (some m))))
    (A' : List I → PeriodicEnergyCoefficients I R) (u' : List I → V) (s' : List I → W)
    (m : ℕ)
    (hu0 : periodicEnergyForm d R A (u' []) = periodicEnergySlotSource d R (s' []))
    (hs0 : ∀ j ∈ T, s' [] (some j) = 0)
    (hA₁ : ∀ j ∈ T, Tendsto (fun t : ℝ ↦ t⁻¹ •
      (periodicEnergyCoefficientTranslate R (θ j t) A - A)) (𝓝[≠] 0) (𝓝 (A' [j])))
    (hA_entry : ∀ β : List I, 1 ≤ β.length → β.length ≤ m + 1 → (∀ l ∈ β, l ∈ T) →
      ∀ j ∈ T, ∀ i q : Option I, Tendsto (fun t : ℝ ↦ t⁻¹ •
        (periodicEnergyEntryTranslate R (θ j t) (A' β i q) - A' β i q))
        (𝓝[≠] 0) (𝓝 (A' (j :: β) i q)))
    (hu' : ∀ β : List I, β.length < m + 1 → (∀ l ∈ β, l ∈ T) → ∀ j ∈ T,
      Tendsto (fun t : ℝ ↦ t⁻¹ • (periodicDirichletTranslate d R (θ j t) (u' β) - u' β))
        (𝓝[≠] 0) (𝓝 (u' (j :: β))))
    (hs' : ∀ β : List I, β.length < m + 1 → (∀ l ∈ β, l ∈ T) → ∀ j ∈ T,
      Tendsto (fun t : ℝ ↦ t⁻¹ • (periodicEnergySlotTranslate R (θ j t) (s' β) - s' β))
        (𝓝[≠] 0) (𝓝 (s' (j :: β))))
    (hε : ∀ j ∈ T, ∀ q ∈ T, ∀ i : Option I, ‖A' [j] i (some q)‖ ≤ ε)
    (hAB : ∀ β : List I, 1 ≤ β.length → β.length ≤ m + 2 → (∀ l ∈ β, l ∈ T) →
      ∀ i q : Option I, ‖A' β i q‖ ≤ B)
    (hsmall : ((m + 1 : ℕ) : ℝ) * C * ε *
      ((Fintype.card (Option I) : ℝ) * (T.card : ℝ)) < 1) :
    ∑ α ∈ tangentialWords T (m + 1), ‖u' α‖ ≤
      (C / (1 - ((m + 1 : ℕ) : ℝ) * C * ε *
        ((Fintype.card (Option I) : ℝ) * (T.card : ℝ)))) *
        (∑ α ∈ tangentialWords T (m + 1), ‖s' α‖ +
          (T.card : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1) *
            ((Fintype.card (Option I) : ℝ) ^ 2 * B +
              2 * (T.card : ℝ) * (Fintype.card (Option I) : ℝ) * B) *
            ∑ r ∈ Finset.range (m + 1), ∑ γ ∈ tangentialWords T r, ‖u' γ‖) := by
  set N : ℝ := (Fintype.card (Option I) : ℝ) with hN
  set Mtop : ℝ := ∑ α ∈ tangentialWords T (m + 1), ‖u' α‖ with hMtop
  set Mlow : ℝ := ∑ r ∈ Finset.range (m + 1), ∑ γ ∈ tangentialWords T r, ‖u' γ‖ with hMlow
  have hMlow_nn : 0 ≤ Mlow :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hlen_sub : ∀ α ∈ tangentialWords T (m + 1),
      ((properSubsplits α).length : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
    intro α hα
    have hl : α.length = m + 1 := ((mem_tangentialWords T).mp hα).1
    have h1 := length_properSubsplits_add_one α
    rw [hl] at h1
    exact_mod_cast (show (properSubsplits α).length ≤ 2 ^ (m + 1) by omega)
  have hpoint : ∀ α ∈ tangentialWords T (m + 1),
      ‖u' α‖ ≤ C * (‖s' α‖ +
        (2 : ℝ) ^ (m + 1) * (N ^ 2 * B + 2 * (T.card : ℝ) * N * B) * Mlow +
        ((dropOneWords α).map fun p ↦
          ∑ q ∈ T, ∑ _i : Option I, ε * ‖u' (q :: p.2)‖).sum) := by
    intro α hα
    obtain ⟨hlen, hmem⟩ := (mem_tangentialWords T).mp hα
    have hbase := norm_tangentialDeriv_leibniz_le d R A θ T hC h0 hV A' u' s'
      hu0 hs0 hA₁ hA_entry hu' hs' (le_of_eq hlen) hmem
    refine hbase.trans (mul_le_mul_of_nonneg_left ?_ hC)
    have hflux : ‖periodicEnergyLeibnizFlux d R A' u' α‖ ≤
        (2 : ℝ) ^ (m + 1) * (N ^ 2 * B) * Mlow := by
      refine (norm_list_sum_le _).trans ?_
      simp only [List.map_map, Function.comp_def]
      refine (list_sum_le_length_mul (properSubsplits α) _ (M := N ^ 2 * B * Mlow) ?_).trans ?_
      · intro p hp
        obtain ⟨hp1, hplen, hpm1, hpm2⟩ := mem_properSubsplits_spec hp
        have hpm1' : ∀ l ∈ p.1, l ∈ T := fun l hl ↦ hmem l (hpm1 l hl)
        have hpm2' : ∀ l ∈ p.2, l ∈ T := fun l hl ↦ hmem l (hpm2 l hl)
        have hAbound : ∑ q : Option I, ∑ i : Option I, ‖A' p.1 i q‖ ≤ N ^ 2 * B := by
          calc ∑ q : Option I, ∑ i : Option I, ‖A' p.1 i q‖
              ≤ ∑ _q : Option I, ∑ _i : Option I, B :=
                Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun i _ ↦
                  hAB p.1 hp1 (by omega) hpm1' i q
            _ = N ^ 2 * B := by
                simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
                ring
        have hu_le : ‖(u' p.2).val‖ ≤ Mlow :=
          norm_le_sum_range_tangentialWords d R T u' (by omega) hpm2'
        exact (norm_periodicEnergyFlux_le R (A' p.1) (u' p.2).val).trans
          (mul_le_mul hAbound hu_le (norm_nonneg _) (by positivity))
      · calc ((properSubsplits α).length : ℝ) * (N ^ 2 * B * Mlow)
            ≤ (2 : ℝ) ^ (m + 1) * (N ^ 2 * B * Mlow) :=
              mul_le_mul_of_nonneg_right (hlen_sub α hα) (by positivity)
          _ = (2 : ℝ) ^ (m + 1) * (N ^ 2 * B) * Mlow := by ring
    have hval_split :
        ∑ q ∈ T, ((properSubsplits α).map fun p ↦
          ∑ i : Option I, (‖A' (q :: p.1) i (some q)‖ * ‖u' p.2‖ +
            ‖A' p.1 i (some q)‖ * ‖u' (q :: p.2)‖)).sum =
        ((properSubsplits α).map fun p ↦
          ∑ q ∈ T, ∑ i : Option I, ‖A' (q :: p.1) i (some q)‖ * ‖u' p.2‖).sum +
        ((properSubsplits α).map fun p ↦
          ∑ q ∈ T, ∑ i : Option I, ‖A' p.1 i (some q)‖ * ‖u' (q :: p.2)‖).sum := by
      have hcomm : ∀ (l : List (List I × List I)) (f : I → List I × List I → ℝ),
          ∑ q ∈ T, (l.map fun p ↦ f q p).sum = (l.map fun p ↦ ∑ q ∈ T, f q p).sum := by
        intro l f
        induction l with
        | nil => simp
        | cons p l ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
          rw [ih]
      rw [hcomm]
      have hadd : ∀ (l : List (List I × List I)),
          (l.map fun p ↦ ∑ q ∈ T, ∑ i : Option I,
            (‖A' (q :: p.1) i (some q)‖ * ‖u' p.2‖ +
              ‖A' p.1 i (some q)‖ * ‖u' (q :: p.2)‖)).sum =
          (l.map fun p ↦ ∑ q ∈ T, ∑ i : Option I,
            ‖A' (q :: p.1) i (some q)‖ * ‖u' p.2‖).sum +
          (l.map fun p ↦ ∑ q ∈ T, ∑ i : Option I,
            ‖A' p.1 i (some q)‖ * ‖u' (q :: p.2)‖).sum := by
        intro l
        induction l with
        | nil => simp
        | cons p l ih => simp [Finset.sum_add_distrib, ih]; ring
      exact hadd _
    have hlow1 : ((properSubsplits α).map fun p ↦
        ∑ q ∈ T, ∑ i : Option I, ‖A' (q :: p.1) i (some q)‖ * ‖u' p.2‖).sum ≤
        (2 : ℝ) ^ (m + 1) * ((T.card : ℝ) * N * B) * Mlow := by
      refine (list_sum_le_length_mul (properSubsplits α) _ (M := (T.card : ℝ) * N * B * Mlow) ?_).trans ?_
      · intro p hp
        obtain ⟨hp1, hplen, hpm1, hpm2⟩ := mem_properSubsplits_spec hp
        have hu_le : ‖u' p.2‖ ≤ Mlow :=
          norm_le_sum_range_tangentialWords d R T u' (by omega) (fun l hl ↦ hmem l (hpm2 l hl))
        calc ∑ q ∈ T, ∑ i : Option I, ‖A' (q :: p.1) i (some q)‖ * ‖u' p.2‖
            ≤ ∑ _q ∈ T, ∑ _i : Option I, B * Mlow :=
              Finset.sum_le_sum fun q hq ↦ Finset.sum_le_sum fun i _ ↦
                mul_le_mul (hAB (q :: p.1) (by simp) (by simp; omega) (fun l hl ↦ by
                  rcases List.mem_cons.mp hl with rfl | hl
                  · exact hq
                  · exact hmem l (hpm1 l hl)) i (some q)) hu_le (norm_nonneg _) hB
          _ = (T.card : ℝ) * N * B * Mlow := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
              ring
      · calc ((properSubsplits α).length : ℝ) * ((T.card : ℝ) * N * B * Mlow)
            ≤ (2 : ℝ) ^ (m + 1) * ((T.card : ℝ) * N * B * Mlow) :=
              mul_le_mul_of_nonneg_right (hlen_sub α hα) (by positivity)
          _ = (2 : ℝ) ^ (m + 1) * ((T.card : ℝ) * N * B) * Mlow := by ring
    have hsplit2 := list_sum_filter_split (properSubsplits α)
      (fun p ↦ decide (p.1.length = 1))
      (fun p ↦ ∑ q ∈ T, ∑ i : Option I, ‖A' p.1 i (some q)‖ * ‖u' (q :: p.2)‖)
    have hlow2 : (((properSubsplits α).filter fun p ↦ !decide (p.1.length = 1)).map fun p ↦
        ∑ q ∈ T, ∑ i : Option I, ‖A' p.1 i (some q)‖ * ‖u' (q :: p.2)‖).sum ≤
        (2 : ℝ) ^ (m + 1) * ((T.card : ℝ) * N * B) * Mlow := by
      refine (list_sum_le_length_mul _ _ (M := (T.card : ℝ) * N * B * Mlow) ?_).trans ?_
      · intro p hp
        simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hp
        obtain ⟨hp_mem, hp_ne⟩ := hp
        obtain ⟨hp1, hplen, hpm1, hpm2⟩ := mem_properSubsplits_spec hp_mem
        calc ∑ q ∈ T, ∑ i : Option I, ‖A' p.1 i (some q)‖ * ‖u' (q :: p.2)‖
            ≤ ∑ _q ∈ T, ∑ _i : Option I, B * Mlow :=
              Finset.sum_le_sum fun q hq ↦ Finset.sum_le_sum fun i _ ↦
                mul_le_mul (hAB p.1 hp1 (by omega) (fun l hl ↦ hmem l (hpm1 l hl)) i (some q))
                  (norm_le_sum_range_tangentialWords d R T u' (by simp; omega) (fun l hl ↦ by
                    rcases List.mem_cons.mp hl with rfl | hl
                    · exact hq
                    · exact hmem l (hpm2 l hl)))
                  (norm_nonneg _) hB
          _ = (T.card : ℝ) * N * B * Mlow := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
              ring
      · have hflen : (((properSubsplits α).filter fun p ↦ !decide (p.1.length = 1)).length : ℝ) ≤
            (2 : ℝ) ^ (m + 1) :=
          (Nat.cast_le.mpr (List.length_filter_le _ _)).trans (hlen_sub α hα)
        calc (((properSubsplits α).filter fun p ↦ !decide (p.1.length = 1)).length : ℝ) *
              ((T.card : ℝ) * N * B * Mlow)
            ≤ (2 : ℝ) ^ (m + 1) * ((T.card : ℝ) * N * B * Mlow) :=
              mul_le_mul_of_nonneg_right hflen (by positivity)
          _ = (2 : ℝ) ^ (m + 1) * ((T.card : ℝ) * N * B) * Mlow := by ring
    have htop : (((properSubsplits α).filter fun p ↦ decide (p.1.length = 1)).map fun p ↦
        ∑ q ∈ T, ∑ i : Option I, ‖A' p.1 i (some q)‖ * ‖u' (q :: p.2)‖).sum ≤
        ((dropOneWords α).map fun p ↦
          ∑ q ∈ T, ∑ _i : Option I, ε * ‖u' (q :: p.2)‖).sum := by
      rw [properSubsplits_filter_length_one, List.map_map]
      have hle : ∀ l : List (I × List I), (∀ p ∈ l, p.1 ∈ T) →
          (l.map fun p ↦ ∑ q ∈ T, ∑ i : Option I, ‖A' [p.1] i (some q)‖ * ‖u' (q :: p.2)‖).sum ≤
          (l.map fun p ↦ ∑ q ∈ T, ∑ _i : Option I, ε * ‖u' (q :: p.2)‖).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons p l ih =>
          simp only [List.map_cons, List.sum_cons]
          refine add_le_add ?_ (ih fun q hq ↦ hl q (List.mem_cons_of_mem _ hq))
          exact Finset.sum_le_sum fun q hq ↦ Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (hε p.1 (hl p (List.mem_cons_self ..)) q hq i) (norm_nonneg _)
      exact hle (dropOneWords α) fun p hp ↦ hmem p.1 (mem_dropOneWords_spec hp).1
    rw [hval_split, hsplit2]
    linarith only [hflux, hlow1, hlow2, htop]
  have hsum : Mtop ≤ C * (∑ α ∈ tangentialWords T (m + 1), ‖s' α‖ +
      (T.card : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1) * (N ^ 2 * B + 2 * (T.card : ℝ) * N * B) *
        Mlow) +
      ((m + 1 : ℕ) : ℝ) * C * ε * (N * (T.card : ℝ)) * Mtop := by
    have hdrop := sum_tangentialWords_dropOneWords T
      (fun γ ↦ ∑ q ∈ T, ∑ _i : Option I, ε * ‖u' (q :: γ)‖) m
    have hdrop_eq : ∑ γ ∈ tangentialWords T m, ∑ q ∈ T, ∑ _i : Option I, ε * ‖u' (q :: γ)‖ =
        N * ε * Mtop := by
      have h1 : ∀ γ : List I, ∑ q ∈ T, ∑ _i : Option I, ε * ‖u' (q :: γ)‖ =
          N * ε * ∑ q ∈ T, ‖u' (q :: γ)‖ := by
        intro γ
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN]
        ring
      rw [Finset.sum_congr rfl fun γ _ ↦ h1 γ, ← Finset.mul_sum, Finset.sum_comm,
        ← sum_tangentialWords_succ T m (fun α ↦ ‖u' α‖)]
    calc Mtop
        ≤ ∑ α ∈ tangentialWords T (m + 1), C * (‖s' α‖ +
            (2 : ℝ) ^ (m + 1) * (N ^ 2 * B + 2 * (T.card : ℝ) * N * B) * Mlow +
            ((dropOneWords α).map fun p ↦
              ∑ q ∈ T, ∑ _i : Option I, ε * ‖u' (q :: p.2)‖).sum) :=
          Finset.sum_le_sum hpoint
      _ = C * (∑ α ∈ tangentialWords T (m + 1), ‖s' α‖ +
            ((tangentialWords T (m + 1)).card : ℝ) *
              ((2 : ℝ) ^ (m + 1) * (N ^ 2 * B + 2 * (T.card : ℝ) * N * B) * Mlow)) +
          C * ∑ α ∈ tangentialWords T (m + 1), ((dropOneWords α).map fun p ↦
            ∑ q ∈ T, ∑ _i : Option I, ε * ‖u' (q :: p.2)‖).sum := by
          simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          ring
      _ = C * (∑ α ∈ tangentialWords T (m + 1), ‖s' α‖ +
            (T.card : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1) *
              (N ^ 2 * B + 2 * (T.card : ℝ) * N * B) * Mlow) +
          ((m + 1 : ℕ) : ℝ) * C * ε * (N * (T.card : ℝ)) * Mtop := by
          rw [card_tangentialWords, Nat.cast_pow, hdrop, hdrop_eq]
          ring
  have hpos : 0 < 1 - ((m + 1 : ℕ) : ℝ) * C * ε * (N * (T.card : ℝ)) := sub_pos.mpr hsmall
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  have he : Mtop * (1 - ((m + 1 : ℕ) : ℝ) * C * ε * (N * (T.card : ℝ))) =
      Mtop - ((m + 1 : ℕ) : ℝ) * C * ε * (N * (T.card : ℝ)) * Mtop := by ring
  rw [he]
  linarith only [hsum]

/-- Explicit constant in the order-`k` tangential energy estimate
`sum_norm_tangentialOrder_le`. -/
def tangentialOrderConst (N tCard : ℕ) (C ε B : ℝ) : ℕ → ℝ
  | 0 => C
  | k + 1 =>
    let denom := 1 - ((k + 1 : ℕ) : ℝ) * C * ε * ((N : ℝ) * (tCard : ℝ))
    let cTop := C / denom
    let cLower := (tCard : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) *
      ((N : ℝ) ^ 2 * B + 2 * (tCard : ℝ) * (N : ℝ) * B)
    cTop + (1 + cTop * cLower) * tangentialOrderConst N tCard C ε B k

theorem tangentialOrderConst_nonneg (N tCard : ℕ) {C ε B : ℝ}
    (hC : 0 ≤ C) (hε0 : 0 ≤ ε) (hB : 0 ≤ B)
    (k : ℕ) (hsmall : (k : ℝ) * C * ε * ((N : ℝ) * (tCard : ℝ)) < 1) :
    0 ≤ tangentialOrderConst N tCard C ε B k := by
  induction k with
  | zero => exact hC
  | succ k ih =>
    have hdenom : 0 < 1 - ((k + 1 : ℕ) : ℝ) * C * ε * ((N : ℝ) * (tCard : ℝ)) :=
      sub_pos.mpr hsmall
    have hprev : (k : ℝ) * C * ε * ((N : ℝ) * (tCard : ℝ)) < 1 := by
      have hnn : 0 ≤ C * ε * ((N : ℝ) * (tCard : ℝ)) := by positivity
      have hk : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      nlinarith only [hsmall, hnn, hk]
    have hcTop : 0 ≤ C / (1 - ((k + 1 : ℕ) : ℝ) * C * ε * ((N : ℝ) * (tCard : ℝ))) :=
      div_nonneg hC (le_of_lt hdenom)
    have hcLower : 0 ≤ (tCard : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) *
        ((N : ℝ) ^ 2 * B + 2 * (tCard : ℝ) * (N : ℝ) * B) := by positivity
    unfold tangentialOrderConst
    exact add_nonneg hcTop (mul_nonneg (by positivity) (ih hprev))

/-- **Tangential energy estimate at every order `k`** (Section 5.5; Theorem 3). For every order `k`,
the sum of the energy norms of all tangential derivatives of order at most `k` is bounded by
`tangentialOrderConst` times the sum of the norms of all tangential derivatives of the source up to
order `k`. -/
theorem sum_norm_tangentialOrder_le [DecidableEq I]
    (A : PeriodicEnergyCoefficients I R) (θ : I → ℝ →+ OuterTorus) (T : Finset I)
    {C ε B : ℝ} (hC : 0 ≤ C) (hε0 : 0 ≤ ε) (hB : 0 ≤ B)
    (h0 : ∀ (w : V) (σ : W), (∀ m ∈ T, σ (some m) = 0) →
      periodicEnergyForm d R A w = periodicEnergySlotSource d R σ → ‖w‖ ≤ C * ‖σ‖)
    (hV : ∀ m ∈ T, ∀ v : V, Tendsto (fun t : ℝ ↦ t⁻¹ •
      (periodicEnergySourceTranslate R (θ m t) (v.val none) - v.val none)) (𝓝[≠] 0)
        (𝓝 (v.val (some m))))
    (A' : List I → PeriodicEnergyCoefficients I R) (u' : List I → V) (s' : List I → W)
    (k : ℕ)
    (hu0 : periodicEnergyForm d R A (u' []) = periodicEnergySlotSource d R (s' []))
    (hs0 : ∀ j ∈ T, s' [] (some j) = 0)
    (hA₁ : ∀ j ∈ T, Tendsto (fun t : ℝ ↦ t⁻¹ •
      (periodicEnergyCoefficientTranslate R (θ j t) A - A)) (𝓝[≠] 0) (𝓝 (A' [j])))
    (hA_entry : ∀ β : List I, 1 ≤ β.length → β.length ≤ k → (∀ l ∈ β, l ∈ T) →
      ∀ j ∈ T, ∀ i q : Option I, Tendsto (fun t : ℝ ↦ t⁻¹ •
        (periodicEnergyEntryTranslate R (θ j t) (A' β i q) - A' β i q))
        (𝓝[≠] 0) (𝓝 (A' (j :: β) i q)))
    (hu' : ∀ β : List I, β.length < k → (∀ l ∈ β, l ∈ T) → ∀ j ∈ T,
      Tendsto (fun t : ℝ ↦ t⁻¹ • (periodicDirichletTranslate d R (θ j t) (u' β) - u' β))
        (𝓝[≠] 0) (𝓝 (u' (j :: β))))
    (hs' : ∀ β : List I, β.length < k → (∀ l ∈ β, l ∈ T) → ∀ j ∈ T,
      Tendsto (fun t : ℝ ↦ t⁻¹ • (periodicEnergySlotTranslate R (θ j t) (s' β) - s' β))
        (𝓝[≠] 0) (𝓝 (s' (j :: β))))
    (hε : ∀ j ∈ T, ∀ q ∈ T, ∀ i : Option I, ‖A' [j] i (some q)‖ ≤ ε)
    (hAB : ∀ β : List I, 1 ≤ β.length → β.length ≤ k + 1 → (∀ l ∈ β, l ∈ T) →
      ∀ i q : Option I, ‖A' β i q‖ ≤ B)
    (hsmall : (k : ℝ) * C * ε * ((Fintype.card (Option I) : ℝ) * (T.card : ℝ)) < 1) :
    ∑ r ∈ Finset.range (k + 1), ∑ α ∈ tangentialWords T r, ‖u' α‖ ≤
      tangentialOrderConst (Fintype.card (Option I)) T.card C ε B k *
        ∑ r ∈ Finset.range (k + 1), ∑ α ∈ tangentialWords T r, ‖s' α‖ := by
  induction k with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, tangentialWords,
      tangentialOrderConst]
    exact h0 (u' []) (s' []) hs0 hu0
  | succ m ih =>
    have hprev_small : (m : ℝ) * C * ε *
        ((Fintype.card (Option I) : ℝ) * (T.card : ℝ)) < 1 := by
      have hnn : 0 ≤ C * ε * ((Fintype.card (Option I) : ℝ) * (T.card : ℝ)) := by positivity
      have hm : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      nlinarith only [hsmall, hnn, hm]
    have hprev := ih
      (fun β h1 h2 hm j hj i q ↦ hA_entry β h1 (by omega) hm j hj i q)
      (fun β h1 hm j hj ↦ hu' β (by omega) hm j hj)
      (fun β h1 hm j hj ↦ hs' β (by omega) hm j hj)
      (fun β h1 h2 hm i q ↦ hAB β h1 (by omega) hm i q)
      hprev_small
    have htop := sum_norm_tangentialOrder_top_le d R A θ T hC hB h0 hV A' u' s' m
      hu0 hs0 hA₁ hA_entry hu' hs' hε hAB hsmall
    set denom := 1 - ((m + 1 : ℕ) : ℝ) * C * ε *
      ((Fintype.card (Option I) : ℝ) * (T.card : ℝ))
    set cTop := C / denom
    set cLower := (T.card : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1) *
      ((Fintype.card (Option I) : ℝ) ^ 2 * B +
        2 * (T.card : ℝ) * (Fintype.card (Option I) : ℝ) * B)
    set K := tangentialOrderConst (Fintype.card (Option I)) T.card C ε B m
    set U := ∑ r ∈ Finset.range (m + 1), ∑ α ∈ tangentialWords T r, ‖u' α‖
    set F := ∑ r ∈ Finset.range (m + 1), ∑ α ∈ tangentialWords T r, ‖s' α‖
    set Snew := ∑ α ∈ tangentialWords T (m + 1), ‖s' α‖
    have hcTop_nn : 0 ≤ cTop := div_nonneg hC (le_of_lt (sub_pos.mpr hsmall))
    have hcLower_nn : 0 ≤ cLower := by positivity
    have hF_nn : 0 ≤ F :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hSnew_nn : 0 ≤ Snew := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hK_nn : 0 ≤ K :=
      tangentialOrderConst_nonneg (Fintype.card (Option I)) T.card hC hε0 hB m hprev_small
    rw [Finset.sum_range_succ (f := fun r ↦ ∑ α ∈ tangentialWords T r, ‖u' α‖) (m + 1),
      Finset.sum_range_succ (f := fun r ↦ ∑ α ∈ tangentialWords T r, ‖s' α‖) (m + 1)]
    change U + ∑ α ∈ tangentialWords T (m + 1), ‖u' α‖ ≤
      (cTop + (1 + cTop * cLower) * K) * (F + Snew)
    have h1 : U + ∑ α ∈ tangentialWords T (m + 1), ‖u' α‖ ≤
        cTop * Snew + (1 + cTop * cLower) * U := by
      linarith only [htop]
    have h2 : (1 + cTop * cLower) * U ≤ (1 + cTop * cLower) * (K * F) :=
      mul_le_mul_of_nonneg_left hprev (by positivity)
    calc U + ∑ α ∈ tangentialWords T (m + 1), ‖u' α‖
        ≤ cTop * Snew + (1 + cTop * cLower) * K * F := by linarith only [h1, h2]
      _ ≤ (cTop + (1 + cTop * cLower) * K) * (F + Snew) := by
          have : 0 ≤ cTop * F + (1 + cTop * cLower) * K * Snew := by positivity
          linarith only [this]

/-- **Tangential energy estimate at every order `k` for matched torus flows** (Section 5.5; Theorem
3). Discharges the strong tangential slot hypothesis `hV` using
`ShiftedStrongSlots.tendsto_periodicEnergyValue_differenceQuotient`. -/
theorem sum_norm_tangentialOrder_le_of_matchingDirections [DecidableEq I]
    (A : PeriodicEnergyCoefficients I R) (θ : I → ℝ →+ OuterTorus) (T : Finset I)
    {C ε B : ℝ} (hC : 0 ≤ C) (hε0 : 0 ≤ ε) (hB : 0 ≤ B)
    (h0 : ∀ (w : V) (σ : W), (∀ m ∈ T, σ (some m) = 0) →
      periodicEnergyForm d R A w = periodicEnergySlotSource d R σ → ‖w‖ ≤ C * ‖σ‖)
    (hθ : ∀ m ∈ T, ∀ t : ℝ, periodicEnergyCover (t • d m) = (θ m t, 0))
    (A' : List I → PeriodicEnergyCoefficients I R) (u' : List I → V) (s' : List I → W)
    (k : ℕ)
    (hu0 : periodicEnergyForm d R A (u' []) = periodicEnergySlotSource d R (s' []))
    (hs0 : ∀ j ∈ T, s' [] (some j) = 0)
    (hA₁ : ∀ j ∈ T, Tendsto (fun t : ℝ ↦ t⁻¹ •
      (periodicEnergyCoefficientTranslate R (θ j t) A - A)) (𝓝[≠] 0) (𝓝 (A' [j])))
    (hA_entry : ∀ β : List I, 1 ≤ β.length → β.length ≤ k → (∀ l ∈ β, l ∈ T) →
      ∀ j ∈ T, ∀ i q : Option I, Tendsto (fun t : ℝ ↦ t⁻¹ •
        (periodicEnergyEntryTranslate R (θ j t) (A' β i q) - A' β i q))
        (𝓝[≠] 0) (𝓝 (A' (j :: β) i q)))
    (hu' : ∀ β : List I, β.length < k → (∀ l ∈ β, l ∈ T) → ∀ j ∈ T,
      Tendsto (fun t : ℝ ↦ t⁻¹ • (periodicDirichletTranslate d R (θ j t) (u' β) - u' β))
        (𝓝[≠] 0) (𝓝 (u' (j :: β))))
    (hs' : ∀ β : List I, β.length < k → (∀ l ∈ β, l ∈ T) → ∀ j ∈ T,
      Tendsto (fun t : ℝ ↦ t⁻¹ • (periodicEnergySlotTranslate R (θ j t) (s' β) - s' β))
        (𝓝[≠] 0) (𝓝 (s' (j :: β))))
    (hε : ∀ j ∈ T, ∀ q ∈ T, ∀ i : Option I, ‖A' [j] i (some q)‖ ≤ ε)
    (hAB : ∀ β : List I, 1 ≤ β.length → β.length ≤ k + 1 → (∀ l ∈ β, l ∈ T) →
      ∀ i q : Option I, ‖A' β i q‖ ≤ B)
    (hsmall : (k : ℝ) * C * ε * ((Fintype.card (Option I) : ℝ) * (T.card : ℝ)) < 1) :
    ∑ r ∈ Finset.range (k + 1), ∑ α ∈ tangentialWords T r, ‖u' α‖ ≤
      tangentialOrderConst (Fintype.card (Option I)) T.card C ε B k *
        ∑ r ∈ Finset.range (k + 1), ∑ α ∈ tangentialWords T r, ‖s' α‖ :=
  sum_norm_tangentialOrder_le d R A θ T hC hε0 hB h0
    (fun m hm v ↦ tendsto_periodicEnergyValue_differenceQuotient d R m (θ m) (hθ m hm) v)
    A' u' s' k hu0 hs0 hA₁ hA_entry hu' hs' hε hAB hsmall

end

end NLW

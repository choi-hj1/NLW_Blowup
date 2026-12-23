module

public import NLW.Angular.JetProducts
public import NLW.Angular.ProfileCoefficient
import NLW.Angular.InwardProfileOperators
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Tactic.Positivity

/-! # Scale estimates for the inward logarithmic convolution -/

public section

open Finset
open scoped BigOperators

namespace NLW

/-- Expand a Cauchy power over ordered tuples of coefficient indices. -/
theorem cauchyPowCoeff_eq_sum_antidiagonalTuple {A : Type*} [CommSemiring A]
    (R : ℕ → A) (l u : ℕ) :
    cauchyPowCoeff R l u = ∑ d ∈ Finset.Nat.antidiagonalTuple l u, ∏ v, R (d v) := by
  classical
  induction l generalizing u with
  | zero =>
    cases u <;> simp
  | succ l ih =>
    rw [cauchyPowCoeff_succ]
    simp_rw [ih, mul_sum]
    rw [← sum_sigma (range (u + 1)) (fun d ↦ Finset.Nat.antidiagonalTuple l (u - d))
      (fun p ↦ R p.1 * ∏ v, R (p.2 v))]
    refine sum_bij (fun p _ ↦ Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp₁, hp₂⟩ := mem_sigma.mp hp
      rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have h₁ := mem_range.mp hp₁
      have h₂ := Finset.Nat.mem_antidiagonalTuple.mp hp₂
      omega
    · intro p hp q hq he
      have h₀ := congrFun he 0
      have ht (v : Fin l) := congrFun he v.succ
      simp only [Fin.cons_zero] at h₀
      simp only [Fin.cons_succ] at ht
      cases p
      cases q
      cases h₀
      congr
      exact funext ht
    · intro d hd
      have hs := Finset.Nat.mem_antidiagonalTuple.mp hd
      rw [Fin.sum_univ_succ] at hs
      refine ⟨⟨d 0, fun v ↦ d v.succ⟩, mem_sigma.mpr ⟨mem_range.mpr (by change d 0 < u + 1; omega),
        Finset.Nat.mem_antidiagonalTuple.mpr (by change (∑ v : Fin l, d v.succ) = u - d 0; omega)⟩, ?_⟩
      exact Fin.cons_self_tail d
    · intro p hp
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]

/-- The three types of factors in the inward velocity coefficient convolution. -/
inductive InwardFactor where
  | fast
  | slow
  | radial
  deriving DecidableEq, Fintype

/-- The first perturbation order at which a factor can occur. -/
@[expose] def InwardFactor.minOrder : InwardFactor → ℕ
  | .fast => 1
  | .slow | .radial => 2

/-- The inward velocity splits into the fast part of the potential, the slow
nonradial part, and the radial background. -/
@[expose] def inwardVelocityFactor {A : Type*} [CommRing A] [Algebra ℚ A]
    (D : ProfileOperators A) (F H Gb : ℕ → A) (i : ℕ) : InwardFactor → A
  | .fast => profileVelocity D F 0 0 i
  | .slow => profileVelocity D 0 H 0 i
  | .radial => profileVelocity D 0 0 Gb i

/-- Summing the three velocity factors recovers the velocity in the profile equation. -/
theorem sum_inwardVelocityFactor {A : Type*} [CommRing A] [Algebra ℚ A]
    (D : ProfileOperators A) (F H Gb : ℕ → A) (i : ℕ) :
    (∑ c, inwardVelocityFactor D F H Gb i c) = profileVelocity D F H Gb i := by
  have huniv : (univ : Finset InwardFactor) =
      {.fast, .slow, .radial} := by
    ext c
    cases c <;> simp
  rw [huniv, sum_insert (by decide), sum_insert (by decide), sum_singleton]
  by_cases h₂ : 2 ≤ i
  · have h₁ : 1 ≤ i := by omega
    simp [inwardVelocityFactor, profileVelocity, profilePotential, h₁, h₂, mul_add]
    abel
  · by_cases h₁ : 1 ≤ i
    · simp [inwardVelocityFactor, profileVelocity, h₁, h₂]
    · simp [inwardVelocityFactor, profileVelocity, h₁, h₂]

/-- Unsupported orders contribute zero in the split velocity expansion. -/
theorem inwardVelocityFactor_eq_zero_of_lt {A : Type*} [CommRing A] [Algebra ℚ A]
    (D : ProfileOperators A) (F H Gb : ℕ → A) (i : ℕ) (c : InwardFactor)
    (hi : i < c.minOrder) : inwardVelocityFactor D F H Gb i c = 0 := by
  cases c <;> simp_all [InwardFactor.minOrder, inwardVelocityFactor, profileVelocity,
    profilePotential]


/-- The degree-`u` logarithmic sum with the specified choices of factor types.
Orders below the first possible index of a factor are removed. -/
@[expose] noncomputable def inwardLogSector {A : Type*} [CommRing A] [Algebra ℚ A]
    (D : ProfileOperators A) (κ : A) (F H Gb : ℕ → A) (u : ℕ)
    (keep : ∀ l, (Fin l → InwardFactor) → Prop) : A := by
  classical
  exact ∑ l ∈ Ico 2 (u + 1), ((-1 : ℚ) ^ l / (l : ℚ)) •
    ∑ d ∈ Finset.Nat.antidiagonalTuple l u,
      ∑ c ∈ univ.filter (fun c ↦ (∀ v, (c v).minOrder ≤ d v) ∧ keep l c),
        κ ^ l * ∏ v, inwardVelocityFactor D F H Gb (d v) (c v)

/-- The radial-subtracted logarithmic coefficient is the sum of the terms
with a fast factor and the terms with no fast factor and at least one slow factor. -/
theorem inward_logCoeff_sub_radial_eq_sectors {A : Type*} [CommRing A] [Algebra ℚ A]
    (D : ProfileOperators A) (κ : A) (F H Gb : ℕ → A) (u : ℕ) :
    logCoeff κ (profileVelocity D F H Gb) u - logCoeff κ (profileVelocity D 0 0 Gb) u =
      inwardLogSector D κ F H Gb u (fun _ c ↦ ∃ v, c v = .fast) +
      inwardLogSector D κ F H Gb u (fun _ c ↦ (∀ v, c v ≠ .fast) ∧ ∃ v, c v = .slow) := by
  classical
  simp only [logCoeff, inwardLogSector, cauchyPowCoeff_eq_sum_antidiagonalTuple,
    prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← Algebra.smul_def,
    ← sum_sub_distrib, ← sum_add_distrib, ← smul_sub, ← smul_add, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [← smul_sum]
  apply congrArg (((-1 : ℚ) ^ l / (l : ℚ)) • ·)
  refine sum_congr rfl fun d _ ↦ ?_
  let f (c : Fin l → InwardFactor) := κ ^ l * ∏ v, inwardVelocityFactor D F H Gb (d v) (c v)
  have hexpand : κ ^ l * ∏ v, profileVelocity D F H Gb (d v) = ∑ c, f c := by
    simp only [← sum_inwardVelocityFactor D F H Gb, Fintype.prod_sum, mul_sum, f]
  rw [hexpand]
  change (∑ c, f c) - f (fun _ ↦ .radial) = _
  rw [← sum_erase_add _ _ (mem_univ (fun _ : Fin l ↦ InwardFactor.radial)), add_sub_cancel_right]
  rw [← sum_filter_add_sum_filter_not (univ.erase (fun _ : Fin l ↦ InwardFactor.radial))
    (fun c ↦ ∃ v, c v = InwardFactor.fast) f]
  congr 1
  · symm
    apply sum_subset
    · intro c hc
      rw [mem_filter, mem_erase]
      obtain ⟨_, _, hfast⟩ := mem_filter.mp hc
      refine ⟨⟨?_, mem_univ _⟩, hfast⟩
      rintro rfl
      obtain ⟨v, hv⟩ := hfast
      cases hv
    · intro c hc hc'
      have hfast := (mem_filter.mp hc).2
      have h : ¬ ∀ v, (c v).minOrder ≤ d v :=
        fun hs ↦ hc' (mem_filter.mpr ⟨mem_univ _, hs, hfast⟩)
      push Not at h
      obtain ⟨v, hv⟩ := h
      exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ v)
        (inwardVelocityFactor_eq_zero_of_lt D F H Gb _ _ hv))
  · symm
    apply sum_subset
    · intro c hc
      obtain ⟨_, _, hnf, ⟨v, hv⟩⟩ := mem_filter.mp hc
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_, mem_univ _⟩, ?_⟩
      · rintro rfl
        cases hv
      · rintro ⟨w, hw⟩
        exact hnf w hw
    · intro c hc hc'
      have hnf (v : Fin l) : c v ≠ .fast := fun h ↦ (mem_filter.mp hc).2 ⟨v, h⟩
      have hslow : ∃ v, c v = .slow := by
        by_contra hn
        apply (mem_erase.mp (mem_filter.mp hc).1).1
        funext v
        cases hv : c v with
        | fast => exact (hnf v hv).elim
        | slow => exact (hn ⟨v, hv⟩).elim
        | radial => rfl
      have h : ¬ ∀ v, (c v).minOrder ≤ d v :=
        fun hs ↦ hc' (mem_filter.mpr ⟨mem_univ _, hs, hnf, hslow⟩)
      push Not at h
      obtain ⟨v, hv⟩ := h
      exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ v)
        (inwardVelocityFactor_eq_zero_of_lt D F H Gb _ _ hv))


/-- A bound for the constants in both sector sums. It counts all colorings and
all ordered tuples, so it is independent of the scale and the evaluation point. -/
@[expose] noncomputable def inwardLogBudget (u n : ℕ) (C : ℝ) : ℝ :=
  ∑ l ∈ Ico 2 (u + 1), ‖(((-1 : ℚ) ^ l / (l : ℚ) : ℚ) : ℂ)‖ *
    (((Finset.Nat.antidiagonalTuple l u).card : ℝ) *
      (Fintype.card (Fin l → InwardFactor) : ℝ) * ((2 * (l : ℝ)) ^ n * C ^ l))

namespace SlowProfile

variable {a : ℝ}

private theorem sector_le (O : ProfileOperators (SlowProfile a))
    (F H Gb : ℕ → SlowProfile a) (u n j : ℕ) (z : profileDomain a)
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (keep : ∀ l, (Fin l → InwardFactor) → Prop)
    (hprod : ∀ l ∈ Ico 2 (u + 1), ∀ d ∈ Finset.Nat.antidiagonalTuple l u,
      ∀ c, (∀ v, (c v).minOrder ≤ d v) → keep l c →
      (kappa a ^ l * ∏ v, inwardVelocityFactor O F H Gb (d v) (c v)).jetSeminorm n j z ≤
        ((2 * (l : ℝ)) ^ n * C ^ l) * B) :
    (inwardLogSector O (kappa a) F H Gb u keep).jetSeminorm n j z ≤ inwardLogBudget u n C * B := by
  classical
  rw [inwardLogSector, inwardLogBudget, sum_mul]
  refine (jetSeminorm_sum_rat_smul_le_of_le _ _ _ n j z
    (fun l ↦ ∑ d ∈ Finset.Nat.antidiagonalTuple l u,
      ∑ c ∈ (univ : Finset (Fin l → InwardFactor)).filter
        (fun c ↦ (∀ v, (c v).minOrder ≤ d v) ∧ keep l c), ((2 * (l : ℝ)) ^ n * C ^ l) * B) ?_).trans ?_
  · intro l hl
    apply (jetSeminorm_sum_le _ _ n j z).trans
    apply sum_le_sum
    intro d hd
    apply (jetSeminorm_sum_le _ _ n j z).trans
    apply sum_le_sum
    intro c hc
    obtain ⟨_, hv, hk⟩ := mem_filter.mp hc
    exact hprod l hl d hd c hv hk
  · apply sum_le_sum
    intro l _
    simp only [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    calc
      _ ≤ ∑ _d ∈ Finset.Nat.antidiagonalTuple l u,
          ∑ _c : Fin l → InwardFactor, (2 * (l : ℝ)) ^ n * (C ^ l * B) := by
        apply sum_le_sum
        intro d _
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ by positivity)
      _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]

private theorem slot_lt_degree {l u : ℕ} {d : Fin l → ℕ}
    (hl : 2 ≤ l) (hd : ∑ v, d v = u) (hpos : ∀ v, 1 ≤ d v) (v : Fin l) : d v < u := by
  have hone : 1 < Fintype.card (Fin l) := by rw [Fintype.card_fin]; omega
  obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card hone v
  have hsum : d w ≤ ∑ x ∈ univ.erase v, d x :=
    single_le_sum (fun x _ ↦ Nat.zero_le (d x)) (mem_erase.mpr ⟨hw, mem_univ w⟩)
  have he := sum_erase_add univ d (mem_univ v)
  have hwp := hpos w
  omega

private theorem decay_le {A X : ℝ} (hA : 0 ≤ A) (hX : 1 ≤ X) {b d : ℕ} (h : b ≤ d) :
    A / X ^ d ≤ A / X ^ b :=
  div_le_div_of_nonneg_left hA (pow_pos (zero_lt_one.trans_le hX) _) (pow_le_pow_right₀ hX h)

/-- A fast factor absorbs all polynomial growth at unit scale. In degree `u`
the whole fast sector costs `D^(8(u-2))`, since every logarithmic monomial
has at least two factors. The slow input retains its `8(i-2)+2` exponent. -/
theorem jetSeminorm_inward_fast_sector_le (O : ProfileOperators (SlowProfile a))
    (F H Gb : ℕ → SlowProfile a) (u n j h : ℕ) (z : profileDomain a) (hz : 0 ≤ z.val.1)
    {D C : ℝ} (hD : 1 ≤ D) (hC : 0 ≤ C)
    (hfast : ∀ i < u, ∀ k ≤ n,
      (inwardVelocityFactor O F H Gb i .fast).jetSeminorm k j z ≤
        C * D ^ (8 * (i - 1)) / (1 + z.val.1) ^ (2 * u + h))
    (hslow : ∀ i < u, ∀ k ≤ n,
      (inwardVelocityFactor O F H Gb i .slow).jetSeminorm k j z ≤ C * D ^ (8 * (i - 2) + 2))
    (hrad : ∀ i < u, ∀ k ≤ n,
      (inwardVelocityFactor O F H Gb i .radial).jetSeminorm k j z ≤ C * (1 + z.val.1) ^ (i - 2)) :
    (inwardLogSector O (kappa a) F H Gb u
        (fun _ c ↦ ∃ v, c v = .fast)).jetSeminorm n j z ≤
      inwardLogBudget u n C * (D ^ (8 * (u - 2)) / (1 + z.val.1) ^ h) := by
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hX : 1 ≤ 1 + z.val.1 := le_add_of_nonneg_right hz
  apply sector_le O F H Gb u n j z hC (by positivity)
  intro l hl d hd c hc hkeep
  obtain ⟨v₀, hv₀⟩ := hkeep
  let p (v : Fin l) := if c v = .radial then d v - 2 else 0
  have hs := Finset.Nat.mem_antidiagonalTuple.mp hd
  have hd₁ (v : Fin l) : 1 ≤ d v :=
    (by cases c v <;> decide : 1 ≤ (c v).minOrder).trans (hc v)
  have hdu (v : Fin l) : d v < u := slot_lt_degree (mem_Ico.mp hl).1 hs hd₁ v
  have hp : (∑ v, p v) ≤ u := by
    rw [← hs]
    exact sum_le_sum fun v _ ↦ by dsimp [p]; split <;> omega
  have hbound := jetSeminorm_incident_fast_prod_le univ
    (fun v ↦ inwardVelocityFactor O F H Gb (d v) (c v)) n j h z hz (fun _ ↦ C)
    hD d p (fun v _ ↦ hd₁ v) (mem_univ v₀) ?_
  · simp only [card_univ, Fintype.card_fin, prod_const, hs] at hbound
    refine hbound.trans ?_
    simp only [mul_div_assoc, ← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact pow_le_pow_right₀ hD (by have := (mem_Ico.mp hl).1; omega)
  · intro v _ k hk
    cases hv : c v with
    | fast =>
      have hdec : (if v = v₀ then (univ : Finset (Fin l)).card + (∑ w, p w) + h else 0) ≤ 2 * u + h := by
        rw [card_univ, Fintype.card_fin]
        have := (mem_Ico.mp hl).2
        split <;> omega
      simp only [hv, p, reduceCtorEq, ite_false, pow_zero, mul_one]
      exact (hfast _ (hdu v) k hk).trans (decay_le (by positivity) hX hdec)
    | slow =>
      have hne : v ≠ v₀ := fun he ↦ by rw [he, hv₀] at hv; cases hv
      simp only [hv, p, reduceCtorEq, ite_false, ite_eq_right hne, pow_zero, mul_one, div_one]
      refine (hslow _ (hdu v) k hk).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hD ?_) hC)
      have hv₂ : 2 ≤ d v := by simpa only [hv, InwardFactor.minOrder] using hc v
      omega
    | radial =>
      have hne : v ≠ v₀ := fun he ↦ by rw [he, hv₀] at hv; cases hv
      simp only [hv, p, ite_true, ite_eq_right hne, pow_zero, div_one]
      refine (hrad _ (hdu v) k hk).trans ?_
      calc
        _ = C * 1 * (1 + z.val.1) ^ (d v - 2) := by rw [mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (one_le_pow₀ hD) hC) (by positivity)

/-- An all-slow nonradial monomial starts with index sum at least `2l`.
At length `l` its pre-inverse cost is `D^(8(u-2l)+4l)`, bounded by
`D^(8(u-2))`. Decay is measured at scale `D²`. -/
theorem jetSeminorm_inward_slow_sector_le (O : ProfileOperators (SlowProfile a))
    (F H Gb : ℕ → SlowProfile a) (u n j h : ℕ) (z : profileDomain a) (hz : 0 ≤ z.val.1)
    {D C : ℝ} (hD : 1 ≤ D) (hC : 0 ≤ C)
    (hslow : ∀ i < u, ∀ k ≤ n,
      (inwardVelocityFactor O F H Gb i .slow).jetSeminorm k j z ≤
        C * D ^ (8 * (i - 2) + 2) / (1 + z.val.1 / D ^ 2) ^ (2 * u + h))
    (hrad : ∀ i < u, ∀ k ≤ n,
      (inwardVelocityFactor O F H Gb i .radial).jetSeminorm k j z ≤ C * (1 + z.val.1) ^ (i - 2)) :
    (inwardLogSector O (kappa a) F H Gb u
        (fun _ c ↦ (∀ v, c v ≠ .fast) ∧ ∃ v, c v = .slow)).jetSeminorm n j z ≤
      inwardLogBudget u n C * (D ^ (8 * (u - 2)) / (1 + z.val.1 / D ^ 2) ^ h) := by
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hX : 1 ≤ 1 + z.val.1 / D ^ 2 := le_add_of_nonneg_right (by positivity)
  apply sector_le O F H Gb u n j z hC (by positivity)
  intro l hl d hd c hc hkeep
  obtain ⟨hnf, v₀, hv₀⟩ := hkeep
  let radial (v : Fin l) := decide (c v = InwardFactor.radial)
  have hs := Finset.Nat.mem_antidiagonalTuple.mp hd
  have hd₂ (v : Fin l) : 2 ≤ d v := by
    cases hv : c v with
    | fast => exact (hnf v hv).elim
    | slow | radial => simpa only [hv, InwardFactor.minOrder] using hc v
  have hdu (v : Fin l) : d v < u :=
    slot_lt_degree (mem_Ico.mp hl).1 hs (fun w ↦ (by decide : 1 ≤ 2).trans (hd₂ w)) v
  have hlu : 2 * l ≤ u := by
    rw [← hs]
    simpa only [sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, Nat.mul_comm l] using
      (sum_le_sum (s := (univ : Finset (Fin l))) (fun v _ ↦ hd₂ v))
  have hp : (∑ v, if radial v then d v - 2 else 0) ≤ u := by
    rw [← hs]
    exact sum_le_sum fun v _ ↦ by split <;> omega
  have hbound := jetSeminorm_incident_slow_prod_le univ
    (fun v ↦ inwardVelocityFactor O F H Gb (d v) (c v)) n j h z hz (fun _ ↦ C)
    hD d radial (fun v _ ↦ hd₂ v) (mem_univ v₀) (by simp [radial, hv₀]) ?_
  · simp only [card_univ, Fintype.card_fin, prod_const, hs] at hbound
    refine hbound.trans ?_
    simp only [mul_div_assoc, ← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact pow_le_pow_right₀ hD (by have := (mem_Ico.mp hl).1; omega)
  · intro v _ k hk
    cases hv : c v with
    | fast => exact (hnf v hv).elim
    | radial => simpa only [hv, radial, decide_true, ite_true] using hrad _ (hdu v) k hk
    | slow =>
      have hdec : (if v = v₀ then (univ : Finset (Fin l)).card + (∑ w, if radial w then d w - 2 else 0) + h
          else 0) ≤ 2 * u + h := by
        rw [card_univ, Fintype.card_fin]
        have := (mem_Ico.mp hl).2
        split <;> omega
      simp only [hv, radial, reduceCtorEq, decide_false, Bool.false_eq_true, ite_false]
      exact (hslow _ (hdu v) k hk).trans (decay_le (by positivity) hX hdec)


/-- The actual radial-subtracted coefficient obeys both decay estimates at once.
In degree `i` this gives the scale in the source for `H_(i-2)` before
the heat inverse. In degree `i+1` the exponent is `8(i-1)`. -/
theorem jetSeminorm_inward_logCoeff_sub_radial_le (O : ProfileOperators (SlowProfile a))
    (F H Gb : ℕ → SlowProfile a) (u n j h : ℕ) (z : profileDomain a) (hz : 0 ≤ z.val.1)
    {D C : ℝ} (hD : 1 ≤ D) (hC : 0 ≤ C)
    (hfast : ∀ i < u, ∀ k ≤ n,
      (inwardVelocityFactor O F H Gb i .fast).jetSeminorm k j z ≤
        C * D ^ (8 * (i - 1)) / (1 + z.val.1) ^ (2 * u + h))
    (hslow : ∀ i < u, ∀ k ≤ n,
      (inwardVelocityFactor O F H Gb i .slow).jetSeminorm k j z ≤
        C * D ^ (8 * (i - 2) + 2) / (1 + z.val.1 / D ^ 2) ^ (2 * u + h))
    (hrad : ∀ i < u, ∀ k ≤ n,
      (inwardVelocityFactor O F H Gb i .radial).jetSeminorm k j z ≤ C * (1 + z.val.1) ^ (i - 2)) :
    (logCoeff (kappa a) (profileVelocity O F H Gb) u -
      logCoeff (kappa a) (profileVelocity O 0 0 Gb) u).jetSeminorm n j z ≤
        inwardLogBudget u n C * (D ^ (8 * (u - 2)) / (1 + z.val.1) ^ h) +
        inwardLogBudget u n C * (D ^ (8 * (u - 2)) / (1 + z.val.1 / D ^ 2) ^ h) := by
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hs₀ (i : ℕ) (hi : i < u) (k : ℕ) (hk : k ≤ n) :
      (inwardVelocityFactor O F H Gb i .slow).jetSeminorm k j z ≤
        C * D ^ (8 * (i - 2) + 2) := by
    refine (hslow i hi k hk).trans ?_
    simpa only [pow_zero, div_one] using
      (decay_le (A := C * D ^ (8 * (i - 2) + 2)) (X := 1 + z.val.1 / D ^ 2)
        (by positivity) (le_add_of_nonneg_right (by positivity)) (Nat.zero_le (2 * u + h)))
  rw [inward_logCoeff_sub_radial_eq_sectors]
  exact (jetSeminorm_add_le _ _ n j z).trans (add_le_add
    (jetSeminorm_inward_fast_sector_le O F H Gb u n j h z hz hD hC hfast hs₀ hrad)
    (jetSeminorm_inward_slow_sector_le O F H Gb u n j h z hz hD hC hslow hrad))

end SlowProfile

private theorem fast_sector_partition {A : Type*} [CommRing A] [Algebra ℚ A]
    (O : ProfileOperators A) (κ : A) (F H Gb : ℕ → A) (u : ℕ) :
    inwardLogSector O κ F H Gb u (fun _ c ↦ ∃ v, c v = .fast) =
      inwardLogSector O κ F H Gb u (fun _ c ↦ ∃! v, c v = .fast) +
      inwardLogSector O κ F H Gb u
        (fun _ c ↦ ∃ v w, v ≠ w ∧ c v = .fast ∧ c w = .fast) := by
  classical
  simp only [inwardLogSector, ← sum_add_distrib, ← smul_add]
  refine sum_congr rfl fun l _ ↦ ?_
  apply congrArg (((-1 : ℚ) ^ l / (l : ℚ)) • ·)
  refine sum_congr rfl fun d _ ↦ ?_
  let s := (univ : Finset (Fin l → InwardFactor)).filter
    (fun c ↦ (∀ v, (c v).minOrder ≤ d v) ∧ ∃ v, c v = .fast)
  change (∑ c ∈ s, _) = _
  rw [← sum_filter_add_sum_filter_not s (fun c ↦ ∃! v, c v = InwardFactor.fast)]
  congr 1
  · apply sum_congr _ (fun _ _ ↦ rfl)
    ext c
    simp only [s, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨⟨hd, _⟩, he⟩ ↦ ⟨hd, he⟩, fun ⟨hd, he⟩ ↦ ⟨⟨hd, he.exists⟩, he⟩⟩
  · apply sum_congr _ (fun _ _ ↦ rfl)
    ext c
    simp only [s, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hd, v, hv⟩, huniq⟩
      refine ⟨hd, v, ?_⟩
      by_contra hn
      apply huniq
      exact ⟨v, hv, fun w hw ↦ by
        by_contra hne
        exact hn ⟨w, Ne.symm hne, hv, hw⟩⟩
    · rintro ⟨hd, v, w, hne, hv, hw⟩
      refine ⟨⟨hd, v, hv⟩, ?_⟩
      rintro ⟨b, _, hu⟩
      exact hne ((hu v hv).trans (hu w hw).symm)

private theorem constant_mul_apply (b : ℂ) (f : RapidSeries) (q : WaveLattice) :
    (RapidSeries.constant b * f) q = b * f q := by
  rw [RapidSeries.mul_apply]
  change latticeConv (b • latticeDelta) f q = b * f q
  rw [lattice_conv_smul_left, lattice_conv_delta_left, smul_eq_mul]

/-- A term with exactly one fast velocity factor has zero joint constant.
The other factors are supported at the joint zero mode, as is the prefactor
`κ^l`. The hypothesis on the fast part is its zero joint mean. -/
theorem inward_single_fast_sector_apply_zero {a : ℝ} (O : ProfileOperators (SlowProfile a))
    (F H Gb : ℕ → SlowProfile a) (u : ℕ) (z : profileDomain a)
    (hf : ∀ i, inwardVelocityFactor O F H Gb i .fast z 0 = 0)
    (hs : ∀ i c, c ≠ .fast → ∀ q ≠ 0, inwardVelocityFactor O F H Gb i c z q = 0) :
    inwardLogSector O (SlowProfile.kappa a) F H Gb u
      (fun _ c ↦ ∃! v, c v = .fast) z 0 = 0 := by
  classical
  let ev : RapidSeries →ₗ[ℚ] ℂ :=
    { toFun := fun f ↦ f 0
      map_add' := fun f g ↦ RapidSeries.add_apply f g _
      map_smul' := fun r f ↦ by
        change (r • f) 0 = r • f 0
        rw [RapidSeries.rat_smul_apply, Algebra.smul_def]
        rfl }
  change ev (SlowProfile.eval z (inwardLogSector _ _ _ _ _ _ _)) = 0
  simp only [inwardLogSector, map_sum, map_smul]
  refine sum_eq_zero fun l _ ↦ ?_
  suffices hsum : (∑ d ∈ Finset.Nat.antidiagonalTuple l u,
      ∑ c ∈ (univ : Finset (Fin l → InwardFactor)).filter
        (fun c ↦ (∀ v, (c v).minOrder ≤ d v) ∧ ∃! v, c v = .fast),
        ev (SlowProfile.eval z (SlowProfile.kappa a ^ l *
          ∏ v, inwardVelocityFactor O F H Gb (d v) (c v)))) = 0 by
    rw [hsum, smul_zero]
  refine sum_eq_zero fun d _ ↦ sum_eq_zero fun c hc ↦ ?_
  obtain ⟨v, hv, huniq⟩ := (mem_filter.mp hc).2.2
  let f (w : Fin l) := SlowProfile.eval z (inwardVelocityFactor O F H Gb (d w) (c w))
  have hconst (w : Fin l) (hw : w ∈ univ.erase v) :
      f w = RapidSeries.constant (f w 0) := by
    apply RapidSeries.ext
    intro q
    by_cases hq : q = 0
    · simp [hq, latticeDelta]
    · simp only [RapidSeries.constant_apply, latticeDelta, ite_eq_right hq, mul_zero]
      exact hs _ _ (fun he ↦ (mem_erase.mp hw).1 (huniq w he)) q hq
  let constHom : ℂ →* RapidSeries :=
    { toFun := RapidSeries.constant
      map_one' := RapidSeries.ext fun q ↦ by simp
      map_mul' := fun b e ↦ (RapidSeries.constant_mul b e).symm }
  have hp : ∃ b : ℂ, (∏ w ∈ univ.erase v, f w) = RapidSeries.constant b := by
    refine ⟨∏ w ∈ univ.erase v, f w 0, ?_⟩
    rw [prod_congr rfl hconst]
    exact (map_prod constHom _ _).symm
  obtain ⟨b, hb⟩ := hp
  rw [map_mul, map_pow, map_prod, eval_inward_kappa]
  change (((RapidSeries.constant (z.val.1 : ℂ)) ^ l) * ∏ w, f w) 0 = 0
  rw [← prod_erase_mul univ f (mem_univ v), hb, ← mul_assoc]
  have hpow : (RapidSeries.constant (z.val.1 : ℂ)) ^ l =
      RapidSeries.constant ((z.val.1 : ℂ) ^ l) :=
    (map_pow constHom (z.val.1 : ℂ) l).symm
  rw [hpow, RapidSeries.constant_mul, constant_mul_apply]
  have hvzero : f v 0 = 0 := by
    simpa only [f, hv, SlowProfile.eval_apply] using hf (d v)
  rw [hvzero, mul_zero]


/-- In the joint constant of the radial-subtracted logarithmic coefficient,
the fast sector starts with two fast factors. The all-slow nonradial sector
also contributes to the same coefficient. -/
theorem inward_logCoeff_sub_radial_apply_zero {a : ℝ} (O : ProfileOperators (SlowProfile a))
    (F H Gb : ℕ → SlowProfile a) (u : ℕ) (z : profileDomain a)
    (hf : ∀ i, inwardVelocityFactor O F H Gb i .fast z 0 = 0)
    (hs : ∀ i c, c ≠ .fast → ∀ q ≠ 0, inwardVelocityFactor O F H Gb i c z q = 0) :
    (logCoeff (SlowProfile.kappa a) (profileVelocity O F H Gb) u -
      logCoeff (SlowProfile.kappa a) (profileVelocity O 0 0 Gb) u) z 0 =
      inwardLogSector O (SlowProfile.kappa a) F H Gb u
        (fun _ c ↦ ∃ v w, v ≠ w ∧ c v = .fast ∧ c w = .fast) z 0 +
      inwardLogSector O (SlowProfile.kappa a) F H Gb u
        (fun _ c ↦ (∀ v, c v ≠ .fast) ∧ ∃ v, c v = .slow) z 0 := by
  rw [inward_logCoeff_sub_radial_eq_sectors, fast_sector_partition]
  simp only [SlowProfile.add_apply, inward_single_fast_sector_apply_zero O F H Gb u z hf hs,
    zero_add]

end NLW

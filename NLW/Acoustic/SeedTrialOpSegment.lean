module

public import NLW.Acoustic.SeedTrialOpPair
public import NLW.Acoustic.SeedRadialTrialJets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The normalized variables of the trial segment in the ball

Proof of Lemma 6.2 in the ball. The reciprocal of `W_b` can be exponentially large.
`SeedTrialOpBase` bounds it in the ratio `α / W_b` and in the contraction of the Hessian of the base
with its gradient, divided by `W_b`. This module bounds the first jet on the trial segment, the
denominator after division by `W_b` and the normalized contraction, together with their changes, by
powers of a polynomial size `Λ`. The trial derivatives enter with the factor `ε`.
-/

public section

set_option linter.concreteInstances false

open Filter
open scoped BigOperators Topology

namespace NLW

variable {n : ℕ} {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The derivative bounds of the base through order `m` at `x`: its first and second jets in a
regular frame, the ratio `α / W_b`, and the contraction of the Hessian with the gradient divided by
`W_b` (proof of Lemma 6.2). -/
structure SeedTrialOpBase [SeedTrialOpWeight] (m k : ℕ) (Λ α : ℝ) (p : D → SeedFirstJet n)
    (H : D → SeedHessianJet n) (x : D) : Prop where
  slope : SeedTrialOpJet m (fun y => (p y).1) x (Λ ^ k)
  space : ∀ i, SeedTrialOpJet m (fun y => (p y).2 i) x (Λ ^ k)
  hess : ∀ i j, SeedTrialOpJet m (fun y => (H y).1 i j) x (Λ ^ k)
  mixed : ∀ i, SeedTrialOpJet m (fun y => (H y).2.1 i) x (Λ ^ k)
  time : SeedTrialOpJet m (fun y => (H y).2.2) x (Λ ^ k)
  gap : SeedTrialOpJet m (fun y => α / seedSpacelike (p y)) x (Λ ^ k)
  contraction : SeedTrialOpJet m (fun y =>
    (∑ i, ∑ j, (H y).1 i j * ((p y).2 i * (p y).2 j)) / seedSpacelike (p y)) x (Λ ^ k)
  ne : seedSpacelike (p x) ≠ 0

/-- The bounds of two trial first jets and of their difference. -/
structure SeedTrialOpFirst [SeedTrialOpWeight] (m : ℕ) (Λ η : ℝ) (k : ℕ) (v w : D → SeedFirstJet n) (x : D) :
    Prop where
  time : SeedTrialOpPair m Λ η k (fun y => (v y).1) (fun y => (w y).1) x
  space : ∀ i, SeedTrialOpPair m Λ η k (fun y => (v y).2 i) (fun y => (w y).2 i) x

/-- The numerical conditions on the size `Λ`, the change `η` and the parameters. -/
structure SeedTrialOpScale (m n : ℕ) (Λ η α ε : ℝ) : Prop where
  threshold : seedTrialOpThreshold m ≤ Λ
  card : (n : ℝ) ≤ Λ
  eta : 0 ≤ η
  alpha : 0 ≤ α
  alpha_le : α ≤ 1
  eps : 0 ≤ ε
  eps_le : ε ≤ 1

namespace SeedTrialOpScale

variable {m : ℕ} {Λ η α ε : ℝ}

theorem two_le (h : SeedTrialOpScale m n Λ η α ε) : 2 ≤ Λ :=
  (two_le_seedTrialOpThreshold m).trans h.threshold

theorem one_le (h : SeedTrialOpScale m n Λ η α ε) : 1 ≤ Λ := one_le_two.trans h.two_le

theorem nonneg (h : SeedTrialOpScale m n Λ η α ε) : 0 ≤ Λ := zero_le_one.trans h.one_le

theorem eps_eta (h : SeedTrialOpScale m n Λ η α ε) : 0 ≤ ε * η := mul_nonneg h.eps h.eta

end SeedTrialOpScale

section

variable {m k : ℕ} {Λ η α ε : ℝ} {τ : D → ℝ} {p v w : D → SeedFirstJet n}
  {H : D → SeedHessianJet n} {x : D}

/-- The time and space components of the first jet on the trial segment. -/
theorem seedTrialOp_segment_pair [SeedTrialOpWeight] (hs : SeedTrialOpScale m n Λ η α ε)
    (hτ : SeedTrialOpJet m τ x 1) (hb : SeedTrialOpBase m k Λ α p H x)
    (hv : SeedTrialOpFirst m Λ η k v w x) :
    SeedTrialOpPair m Λ (ε * η) (2 * k + 3)
      (fun y => (seedJetSegment (p y) (v y) (α * ε / 2) (τ y)).1)
      (fun y => (seedJetSegment (p y) (w y) (α * ε / 2) (τ y)).1) x ∧
    ∀ i, SeedTrialOpPair m Λ (ε * η) (2 * k + 3)
      (fun y => (seedJetSegment (p y) (v y) (α * ε / 2) (τ y)).2 i)
      (fun y => (seedJetSegment (p y) (w y) (α * ε / 2) (τ y)).2 i) x := by
  have h0 := hs.nonneg
  have hη := hs.eps_eta
  have hc : |α / 2| ≤ Λ ^ 0 := by
    rw [pow_zero, abs_of_nonneg (by linarith [hs.alpha])]
    linarith [hs.alpha_le]
  have hT : SeedTrialOpPair m Λ (ε * η) 1 (fun y => τ y * (α / 2)) (fun y => τ y * (α / 2)) x :=
    (SeedTrialOpPair.same (k := 0) (by simpa only [pow_zero] using hτ) h0 hη).mul
      (SeedTrialOpPair.const hc h0 hη) hs.threshold hη
  have key {P V W : D → ℝ} (hP : SeedTrialOpJet m P x (Λ ^ k))
      (hV : SeedTrialOpPair m Λ η k V W x) :
      SeedTrialOpPair m Λ (ε * η) (2 * k + 3)
        (fun y => P y + τ y * (α * ε / 2 * V y)) (fun y => P y + τ y * (α * ε / 2 * W y)) x := by
    have h := (SeedTrialOpPair.same hP h0 hη).add
      (hT.mul (hV.const_mul hs.eps hs.eps_le h0) hs.threshold hη) hs.two_le hη
    refine ((h.congr (Eventually.of_forall fun y => ?_)
      (Eventually.of_forall fun y => ?_)).mono hs.one_le hη (by omega))
    · ring
    · ring
  exact ⟨key hb.slope hv.time, fun i => key (hb.space i) (hv.space i)⟩

/-- The base gap does not vanish near the point. -/
theorem SeedTrialOpBase.eventually_ne [SeedTrialOpWeight] (hb : SeedTrialOpBase m k Λ α p H x) :
    ∀ᶠ y in 𝓝 x, seedSpacelike (p y) ≠ 0 := by
  have hc : ContinuousAt (fun y => seedSpacelike (p y)) x := by
    unfold seedSpacelike
    exact continuousAt_const.sub (tendsto_finsetSum _ fun i _ =>
      ((hb.space i).smooth.continuousAt.pow 2))
  exact hc.eventually_ne hb.ne

/-- The denominator after division by `W_b` (proof of Lemma 6.2). -/
theorem exists_seedTrialOp_gap_pair (m k : ℕ) : ∃ N : ℕ, ∀ [SeedTrialOpWeight] {Λ η α ε : ℝ} {τ : D → ℝ}
    {p v w : D → SeedFirstJet n} {H : D → SeedHessianJet n} {x : D},
    SeedTrialOpScale m n Λ η α ε → SeedTrialOpJet m τ x 1 → SeedTrialOpBase m k Λ α p H x →
    SeedTrialOpFirst m Λ η k v w x →
    SeedTrialOpPair m Λ (ε * η) N
      (fun y => seedSpacelike (seedJetSegment (p y) (v y) (α * ε / 2) (τ y)) /
        seedSpacelike (p y))
      (fun y => seedSpacelike (seedJetSegment (p y) (w y) (α * ε / 2) (τ y)) /
        seedSpacelike (p y)) x := by
  apply Exists.intro
  intro _ Λ η α ε τ p v w H x hs hτ hb hv
  have h0 := hs.nonneg
  have hη := hs.eps_eta
  have hc : |(1 : ℝ) / 2| ≤ Λ ^ 0 := by rw [pow_zero]; norm_num [abs_of_pos]
  have h1 : |(1 : ℝ)| ≤ Λ ^ 0 := by rw [pow_zero, abs_one]
  have hX := (seedTrialOp_segment_pair hs hτ hb hv).2
  have hT := SeedTrialOpPair.same (k := 0) (by simpa only [pow_zero] using hτ) h0 hη
  have hG := SeedTrialOpPair.same hb.gap h0 hη
  have h := (SeedTrialOpPair.const (x := x) (m := m) h1 h0 hη).sub
    ((((hT.mul (SeedTrialOpPair.const hc h0 hη) hs.threshold hη).mul hG hs.threshold hη).mul
      (SeedTrialOpPair.sum (fun i => ((hv.space i).const_mul hs.eps hs.eps_le h0).mul
        ((SeedTrialOpPair.same (hb.space i) h0 hη).add (hX i) hs.two_le hη) hs.threshold hη)
        (by simpa using hs.card) h0 hη) hs.threshold hη)) hs.two_le hη
  refine h.congr ?_ ?_
  all_goals
    filter_upwards [hb.eventually_ne] with y hy
    rw [seed_normalized_gap _ _ _ _ _ hy, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [seed_jet_segment_space]
    ring

/-- The contraction of the fixed Hessian with the gradient on the segment, divided by `W_b` (proof
of Lemma 6.2), in an arbitrary regular frame. -/
theorem exists_seedTrialOp_contraction_pair (m k : ℕ) : ∃ N : ℕ, ∀ [SeedTrialOpWeight] {Λ η α ε : ℝ} {τ : D → ℝ}
    {p v w : D → SeedFirstJet n} {H : D → SeedHessianJet n} {x : D},
    SeedTrialOpScale m n Λ η α ε → SeedTrialOpJet m τ x 1 → SeedTrialOpBase m k Λ α p H x →
    SeedTrialOpFirst m Λ η k v w x →
    let J := fun (u : D → SeedFirstJet n) (y : D) =>
      (∑ i, ∑ j, (H y).1 i j * ((seedJetSegment (p y) (u y) (α * ε / 2) (τ y)).2 i *
        (seedJetSegment (p y) (u y) (α * ε / 2) (τ y)).2 j)) / seedSpacelike (p y)
    SeedTrialOpPair m Λ (ε * η) N (J v) (J w) x := by
  apply Exists.intro
  intro _ Λ η α ε τ p v w H x hs hτ hb hv
  have h0 := hs.nonneg
  have hη := hs.eps_eta
  have hc : |(1 : ℝ) / 2| ≤ Λ ^ 0 := by rw [pow_zero]; norm_num [abs_of_pos]
  have hX := (seedTrialOp_segment_pair hs hτ hb hv).2
  have hT := (SeedTrialOpPair.same (k := 0) (by simpa only [pow_zero] using hτ) h0 hη).mul
    (SeedTrialOpPair.const hc h0 hη) hs.threshold hη
  have hG := SeedTrialOpPair.same hb.gap h0 hη
  have hV := fun i => (hv.space i).const_mul hs.eps hs.eps_le h0
  have hP := fun i => SeedTrialOpPair.same (hb.space i) h0 hη
  have h := (SeedTrialOpPair.same hb.contraction h0 hη).add
    (((hT.mul hG hs.threshold hη).mul
      (SeedTrialOpPair.sum (fun i => SeedTrialOpPair.sum (fun j =>
        (SeedTrialOpPair.same (hb.hess i j) h0 hη).mul
          (((hV i).mul (hP j) hs.threshold hη).add
            ((hX i).mul (hV j) hs.threshold hη) hs.two_le hη) hs.threshold hη)
        (by simpa using hs.card) h0 hη) (by simpa using hs.card) h0 hη)
      hs.threshold hη)) hs.two_le hη
  refine h.congr (Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
  all_goals
    simp only [seed_jet_segment_space, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

end

end NLW

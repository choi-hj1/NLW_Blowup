module

public import NLW.Acoustic.SeedTrialOpSegment
public import NLW.Acoustic.SeedTrialOpAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The coefficients of the trial operator in the ball

Lemma 6.2. The operator (6.1) of a trial field `v` applied to fixed test jets `(q, K)` has
polynomial bounds through any fixed order. The difference for two trial fields is at most `ε` times
a polynomial factor times the difference of the first jets of the fields, in the same derivatives.
No bound on `1 / W_b` alone is used.
-/

public section

set_option linter.concreteInstances false

open Filter Set MeasureTheory
open scoped BigOperators Topology Interval

namespace NLW

variable {n : ℕ} {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The first and the second jet of the argument of the operator, with derivatives
through order `m` at most `Λ ^ k`. Constant test jets give the coefficients. -/
structure SeedTrialOpTest [SeedTrialOpWeight] (m k : ℕ) (Λ : ℝ) (q : D → SeedFirstJet n) (K : D → SeedHessianJet n)
    (x : D) : Prop where
  time : SeedTrialOpJet m (fun y => (q y).1) x (Λ ^ k)
  space : ∀ i, SeedTrialOpJet m (fun y => (q y).2 i) x (Λ ^ k)
  hess : ∀ i j, SeedTrialOpJet m (fun y => (K y).1 i j) x (Λ ^ k)
  mixed : ∀ i, SeedTrialOpJet m (fun y => (K y).2.1 i) x (Λ ^ k)
  second : SeedTrialOpJet m (fun y => (K y).2.2) x (Λ ^ k)

/-- The two normalized denominators on the trial segment are at least one half. -/
structure SeedTrialOpGap (α c : ℝ) (p v : SeedFirstJet n) (t : ℝ) : Prop where
  space : 1 / 2 ≤ |seedSpacelike (seedJetSegment p v c t) / seedSpacelike p|
  time : 1 / 2 ≤ |seedSlope (seedJetSegment p v c t)|

private theorem ne_zero_of_half_le {a : ℝ} (h : 1 / 2 ≤ |a|) : a ≠ 0 := by
  rintro rfl
  rw [abs_zero] at h
  norm_num at h

private theorem abs_two_le {m : ℕ} {Λ η α ε : ℝ} (hs : SeedTrialOpScale m n Λ η α ε) {c : ℝ}
    (hc : |c| ≤ 4) : |c| ≤ Λ ^ 2 := by
  have h := mul_le_mul hs.two_le hs.two_le zero_le_two hs.nonneg
  nlinarith [h]

/-- The principal tensor at the end of a segment, applied to a fixed test Hessian. -/
theorem exists_seedTrialOp_principal_pair (m k : ℕ) : ∃ N : ℕ, ∀ [SeedTrialOpWeight] {Λ η α ε : ℝ} {τ : D → ℝ}
    {p v w : D → SeedFirstJet n} {H : D → SeedHessianJet n} {x : D},
    SeedTrialOpScale m n Λ η α ε → SeedTrialOpJet m τ x 1 → SeedTrialOpBase m k Λ α p H x →
    SeedTrialOpFirst m Λ η k v w x →
    SeedTrialOpGap α (α * ε / 2) (p x) (v x) (τ x) →
    SeedTrialOpGap α (α * ε / 2) (p x) (w x) (τ x) →
    ∀ {q : D → SeedFirstJet n} {K : D → SeedHessianJet n}, SeedTrialOpTest m k Λ q K x →
    SeedTrialOpPair m Λ (ε * η) N
      (fun y => seedContract (K y) (seedTensor α (seedJetSegment (p y) (v y) (α * ε / 2) (τ y))))
      (fun y => seedContract (K y) (seedTensor α (seedJetSegment (p y) (w y) (α * ε / 2) (τ y))))
      x := by
  obtain ⟨N, hN⟩ := exists_seedTrialOp_gap_pair (n := n) (D := D) m k
  apply Exists.intro
  intro _ Λ η α ε τ p v w H x hs hτ hb hv hgv hgw q K hK
  have h0 := hs.nonneg
  have hη := hs.eps_eta
  obtain ⟨hA, hX⟩ := seedTrialOp_segment_pair hs hτ hb hv
  have hG := SeedTrialOpPair.same hb.gap h0 hη
  have hone : |(1 : ℝ)| ≤ Λ ^ 0 := by rw [pow_zero, abs_one]
  have h1 {c : ℝ} (hc : |c| ≤ 1) : |c| ≤ Λ ^ 0 := by rwa [pow_zero]
  have hk : |(1 + 2 * α : ℝ)| ≤ Λ ^ 2 := abs_two_le hs (by
    rw [abs_of_nonneg (by linarith [hs.alpha])]
    linarith [hs.alpha_le])
  have h2 : |(2 : ℝ)| ≤ Λ ^ 2 := abs_two_le hs (by norm_num [abs_of_pos])
  have hd := (hN hs hτ hb hv).inv hs.threshold hη hgv.space hgw.space
  have hw := ((SeedTrialOpPair.const (x := x) (m := m) hone h0 hη).add hA hs.two_le hη).inv
    hs.threshold hη hgv.time hgw.time
  have hT1 := SeedTrialOpPair.sum (fun i => SeedTrialOpPair.sum (fun j =>
    (SeedTrialOpPair.same (hK.hess i j) h0 hη).mul
      ((SeedTrialOpPair.const (x := x) (m := m) (c := if i = j then (1 : ℝ) else 0)
          (h1 (by split_ifs <;> simp)) h0 hη).sub
        ((((SeedTrialOpPair.const (x := x) (m := m) h2 h0 hη).mul hG hs.threshold hη).mul
          ((hX i).mul (hX j) hs.threshold hη) hs.threshold hη).mul hd hs.threshold hη)
        hs.two_le hη) hs.threshold hη)
    (by simpa using hs.card) h0 hη) (by simpa using hs.card) h0 hη
  have hT2 := SeedTrialOpPair.sum (fun i =>
    ((SeedTrialOpPair.const (x := x) (m := m) h2 h0 hη).mul
      (SeedTrialOpPair.same (hK.mixed i) h0 hη) hs.threshold hη).mul
      (((SeedTrialOpPair.const (x := x) (m := m) hk h0 hη).mul (hX i) hs.threshold hη).mul hw
        hs.threshold hη).neg hs.threshold hη) (by simpa using hs.card) h0 hη
  have hW := (SeedTrialOpPair.const (x := x) (m := m) hone h0 hη).sub
    (SeedTrialOpPair.sum (fun i => (hX i).mul (hX i) hs.threshold hη)
      (by simpa using hs.card) h0 hη) hs.two_le hη
  have hT3 := (SeedTrialOpPair.same hK.second h0 hη).mul
    ((((SeedTrialOpPair.const (x := x) (m := m) hk h0 hη).mul hW hs.threshold hη).mul
      (hw.mul hw hs.threshold hη) hs.threshold hη).neg) hs.threshold hη
  refine ((hT1.add hT2 hs.two_le hη).add hT3 hs.two_le hη).congr ?_ ?_
  all_goals
    filter_upwards [hb.eventually_ne] with y hy
    rw [seedContract_apply]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [seedTensor, inv_div]
        field_simp
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp only [seedTensor, seedSlope, div_eq_mul_inv]
        ring
    · simp only [seedTensor, seedSlope, seedSpacelike, div_eq_mul_inv, pow_two, mul_inv]
      ring

/-- The contracted first variation in the normalized variables. The ratio of the
contraction of the Hessian with the gradient to the base gap `b` appears once. -/
private theorem seedTrialOp_variation_normalized (α : ℝ) {b : ℝ} (X q : SeedFirstJet n)
    (H : SeedHessianJet n) (hb : b ≠ 0) (hd : seedSpacelike X / b ≠ 0) :
    seedContract H (seedTensorVariation α X q) =
      -(2 * (α / b)) * ((∑ i, ∑ j, H.1 i j * (q.2 i * X.2 j + X.2 i * q.2 j)) *
          (seedSpacelike X / b)⁻¹ -
        ((∑ i, ∑ j, H.1 i j * (X.2 i * X.2 j)) / b * -(2 * ∑ i, X.2 i * q.2 i)) *
          ((seedSpacelike X / b)⁻¹ * (seedSpacelike X / b)⁻¹)) +
      (∑ i, 2 * H.2.1 i * -((1 + 2 * α) * (q.2 i * (1 + X.1) - X.2 i * q.1) *
        ((1 + X.1)⁻¹ * (1 + X.1)⁻¹))) +
      H.2.2 * -((1 + 2 * α) * (-(2 * ∑ i, X.2 i * q.2 i) * ((1 + X.1) * (1 + X.1)) -
        (1 - ∑ i, X.2 i * X.2 i) * (2 * (1 + X.1) * q.1)) *
          (((1 + X.1)⁻¹ * (1 + X.1)⁻¹) * ((1 + X.1)⁻¹ * (1 + X.1)⁻¹))) := by
  have hW : seedSpacelike X ≠ 0 := fun h => hd (by rw [h, zero_div])
  have hdot : seedSpacelikeVariation X q = -(2 * ∑ i, X.2 i * q.2 i) := by
    rw [seedSpacelikeVariation, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [seed_contracted_variation_normalized α b X q H hb hW, hdot]
  have hJ : seedContract H (fun i j => X.2 i * X.2 j, 0, 0) =
      ∑ i, ∑ j, H.1 i j * (X.2 i * X.2 j) := by
    rw [seedContract_apply]
    simp
  rw [hJ]
  congr 1
  · congr 1
    · rw [div_eq_mul_inv _ (seedSpacelike X / b), div_eq_mul_inv _ ((seedSpacelike X / b) ^ 2),
        pow_two, mul_inv]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [seedTensorVariation, seedSlope, div_eq_mul_inv, pow_two, mul_inv]
      ring
  · simp only [seedTensorVariation, seedSlope, seedSpacelike, hdot, div_eq_mul_inv, pow_two,
      mul_inv]
    ring

/-- The first variation of the tensor on the segment, contracted with the fixed Hessian of the base
(proof of Lemma 6.2). -/
theorem exists_seedTrialOp_variation_pair (m k : ℕ) : ∃ N : ℕ, ∀ [SeedTrialOpWeight] {Λ η α ε : ℝ} {τ : D → ℝ}
    {p v w : D → SeedFirstJet n} {H : D → SeedHessianJet n} {x : D},
    SeedTrialOpScale m n Λ η α ε → SeedTrialOpJet m τ x 1 → SeedTrialOpBase m k Λ α p H x →
    SeedTrialOpFirst m Λ η k v w x →
    SeedTrialOpGap α (α * ε / 2) (p x) (v x) (τ x) →
    SeedTrialOpGap α (α * ε / 2) (p x) (w x) (τ x) →
    ∀ {q : D → SeedFirstJet n} {K : D → SeedHessianJet n}, SeedTrialOpTest m k Λ q K x →
    SeedTrialOpPair m Λ (ε * η) N
      (fun y => seedContract (H y)
        (seedTensorVariation α (seedJetSegment (p y) (v y) (α * ε / 2) (τ y)) (q y)))
      (fun y => seedContract (H y)
        (seedTensorVariation α (seedJetSegment (p y) (w y) (α * ε / 2) (τ y)) (q y))) x := by
  obtain ⟨N, hN⟩ := exists_seedTrialOp_gap_pair (n := n) (D := D) m k
  obtain ⟨M, hM⟩ := exists_seedTrialOp_contraction_pair (n := n) (D := D) m k
  apply Exists.intro
  intro _ Λ η α ε τ p v w H x hs hτ hb hv hgv hgw q K hK
  have h0 := hs.nonneg
  have hη := hs.eps_eta
  obtain ⟨hA, hX⟩ := seedTrialOp_segment_pair hs hτ hb hv
  have hG := SeedTrialOpPair.same hb.gap h0 hη
  have hH := fun i j => SeedTrialOpPair.same (hb.hess i j) h0 hη
  have hB := fun i => SeedTrialOpPair.same (hb.mixed i) h0 hη
  have hone : |(1 : ℝ)| ≤ Λ ^ 0 := by rw [pow_zero, abs_one]
  have hqt := SeedTrialOpPair.same hK.time h0 hη
  have hqs := fun i => SeedTrialOpPair.same (hK.space i) h0 hη
  have hk : |(1 + 2 * α : ℝ)| ≤ Λ ^ 2 := abs_two_le hs (by
    rw [abs_of_nonneg (by linarith [hs.alpha])]
    linarith [hs.alpha_le])
  have h2 : |(2 : ℝ)| ≤ Λ ^ 2 := abs_two_le hs (by norm_num [abs_of_pos])
  have cst {c : ℝ} {r : ℕ} (hc : |c| ≤ Λ ^ r) :=
    SeedTrialOpPair.const (x := x) (m := m) hc h0 hη
  have hgap := hN hs hτ hb hv
  have hd := hgap.inv hs.threshold hη hgv.space hgw.space
  have hwp := (cst hone).add hA hs.two_le hη
  have hw := hwp.inv hs.threshold hη hgv.time hgw.time
  have hJ := hM hs hτ hb hv
  have hdot := ((cst h2).mul (SeedTrialOpPair.sum (fun i => (hX i).mul (hqs i)
    hs.threshold hη) (by simpa using hs.card) h0 hη) hs.threshold hη).neg
  have hS := SeedTrialOpPair.sum (fun i => SeedTrialOpPair.sum (fun j =>
    (hH i j).mul (((hqs i).mul (hX j) hs.threshold hη).add
      ((hX i).mul (hqs j) hs.threshold hη) hs.two_le hη) hs.threshold hη)
    (by simpa using hs.card) h0 hη) (by simpa using hs.card) h0 hη
  have hT1 := (((cst h2).mul hG hs.threshold hη).neg).mul
    ((hS.mul hd hs.threshold hη).sub ((hJ.mul hdot hs.threshold hη).mul
      (hd.mul hd hs.threshold hη) hs.threshold hη) hs.two_le hη) hs.threshold hη
  have hT2 := SeedTrialOpPair.sum (fun i => ((cst h2).mul (hB i) hs.threshold hη).mul
    ((((cst hk).mul (((hqs i).mul hwp hs.threshold hη).sub
      ((hX i).mul hqt hs.threshold hη) hs.two_le hη) hs.threshold hη).mul
      (hw.mul hw hs.threshold hη) hs.threshold hη).neg) hs.threshold hη)
    (by simpa using hs.card) h0 hη
  have hW := (cst hone).sub (SeedTrialOpPair.sum (fun i => (hX i).mul (hX i) hs.threshold hη)
      (by simpa using hs.card) h0 hη) hs.two_le hη
  have hw2 := hw.mul hw hs.threshold hη
  have hT3 := (SeedTrialOpPair.same hb.time h0 hη).mul
    ((((cst hk).mul (((hdot.mul (hwp.mul hwp hs.threshold hη) hs.threshold hη).sub
      (hW.mul (((cst h2).mul hwp hs.threshold hη).mul hqt hs.threshold hη)
        hs.threshold hη) hs.two_le hη)) hs.threshold hη).mul
      (hw2.mul hw2 hs.threshold hη) hs.threshold hη).neg) hs.threshold hη
  refine ((hT1.add hT2 hs.two_le hη).add hT3 hs.two_le hη).congr ?_ ?_
  · filter_upwards [hb.eventually_ne, hgap.left.smooth.continuousAt.eventually_ne
      (ne_zero_of_half_le hgv.space)] with y hy hyd
    exact seedTrialOp_variation_normalized α _ (q y) (H y) hy hyd
  · filter_upwards [hb.eventually_ne, hgap.right.smooth.continuousAt.eventually_ne
      (ne_zero_of_half_le hgw.space)] with y hy hyd
    exact seedTrialOp_variation_normalized α _ (q y) (H y) hy hyd

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The bounds of the base do not see the segment parameter. -/
theorem SeedTrialOpBase.fst [SeedTrialOpWeight] {m k : ℕ} {Λ α : ℝ} {p : E → SeedFirstJet n}
    {H : E → SeedHessianJet n} {x : E} (h : SeedTrialOpBase m k Λ α p H x) (t : ℝ) :
    SeedTrialOpBase m k Λ α (fun z : E × ℝ => p z.1) (fun z => H z.1) (x, t) where
  slope := h.slope.fst t
  space i := (h.space i).fst t
  hess i j := (h.hess i j).fst t
  mixed i := (h.mixed i).fst t
  time := h.time.fst t
  gap := h.gap.fst t
  contraction := h.contraction.fst t
  ne := h.ne

theorem SeedTrialOpFirst.fst [SeedTrialOpWeight] {m k : ℕ} {Λ η : ℝ} {v w : E → SeedFirstJet n} {x : E}
    (h : SeedTrialOpFirst m Λ η k v w x) (t : ℝ) :
    SeedTrialOpFirst m Λ η k (fun z : E × ℝ => v z.1) (fun z => w z.1) (x, t) :=
  ⟨h.time.fst t, fun i => (h.space i).fst t⟩

theorem SeedTrialOpTest.fst [SeedTrialOpWeight] {m k : ℕ} {Λ : ℝ} {q : E → SeedFirstJet n}
    {K : E → SeedHessianJet n} {x : E} (h : SeedTrialOpTest m k Λ q K x) (t : ℝ) :
    SeedTrialOpTest m k Λ (fun z : E × ℝ => q z.1) (fun z => K z.1) (x, t) :=
  ⟨h.time.fst t, fun i => (h.space i).fst t, fun i j => (h.hess i j).fst t,
    fun i => (h.mixed i).fst t, h.second.fst t⟩

/-- Proof of Lemma 6.2: the coefficients of the operator of a trial field in the ball. For an
argument whose jets `q, K` have derivatives through order `m` at most `Λ ^ k`, in particular for
constant jets with entries at most one, the operator of `v` and that of `w` have derivatives through
order `m` at most `Λ ^ N`, and their difference is at most `Λ ^ N * (ε * η)`, where `η` bounds the
difference of the first jets of `v` and `w` in the same derivatives at the point. Assumed are the
bounds of the base in `SeedTrialOpBase`, which involve `1 / W_b` only in the ratio `α / W_b` and in
the normalized contraction, and the lower bound one half of the two normalized denominators on the
segments. The exponent may depend on `m`, `k` and the dimension `n`.
-/
theorem exists_seedTrialOperator_pair (m k : ℕ) : ∃ N : ℕ, ∀ [SeedTrialOpWeight] {Λ η α ε : ℝ}
    {p v w : E → SeedFirstJet n} {H : E → SeedHessianJet n} {x : E},
    SeedTrialOpScale m n Λ η α ε → SeedTrialOpBase m k Λ α p H x →
    SeedTrialOpFirst m Λ η k v w x →
    (∀ t ∈ Icc (0 : ℝ) 1, SeedTrialOpGap α (α * ε / 2) (p x) (v x) t) →
    (∀ t ∈ Icc (0 : ℝ) 1, SeedTrialOpGap α (α * ε / 2) (p x) (w x) t) →
    ∀ {q : E → SeedFirstJet n} {K : E → SeedHessianJet n}, SeedTrialOpTest m k Λ q K x →
    SeedTrialOpPair m Λ (ε * η) N
      (fun y => seedTrialOperator α (α * ε / 2) (p y) (v y) (q y) (H y) (K y))
      (fun y => seedTrialOperator α (α * ε / 2) (p y) (w y) (q y) (H y) (K y)) x := by
  obtain ⟨N, hN⟩ := exists_seedTrialOp_principal_pair (n := n) (D := E × ℝ) m k
  obtain ⟨M, hM⟩ := exists_seedTrialOp_variation_pair (n := n) (D := E × ℝ) m k
  refine ⟨N + M + 1, ?_⟩
  intro _ Λ η α ε p v w H x hs hb hv hgv hgw q K hK
  have ht1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hτ {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      SeedTrialOpJet m (fun z : E × ℝ => z.2) (x, t) 1 :=
    SeedTrialOpJet.snd (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
  exact (hN hs (hτ ht1) (hb.fst 1) (hv.fst 1) (hgv 1 ht1) (hgw 1 ht1) (hK.fst 1)).slice.add
    (SeedTrialOpPair.average fun t ht =>
      hM hs (hτ ht) (hb.fst t) (hv.fst t) (hgv t ht) (hgw t ht) (hK.fst t)) hs.two_le hs.eps_eta

end

end NLW
